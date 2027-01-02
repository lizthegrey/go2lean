package translate

import "go/types"

// The variables of another package that no state has (issue #1897).
//
// A trusted function can read a package-level variable of another package of the
// program, itself or in a function that it calls. If the variable can change, the
// model must not give one value for two calls. It does not if the variable is a
// field of the state of its package: then the state is in the one of this package
// (packageViews), and the contract does not say that the field is the same after a
// call. But go2lean refuses many variables that change: a function, a pointer, a
// bytes.Buffer. Such a variable is in no state, and nothing says so to the
// importer. So a function that names one is an input for the importers of its
// package (findOwnHidden). In its own package go2lean gives an error at the
// variable. A body that names a variable of another package itself is an input
// too, if the variable can change (findHiddenReads).

// A globalVar is a package-level variable of the program.
type globalVar struct{ path, name string }

// findHiddenReads makes each function an input that names a variable of another package
// that can change, itself or in a function of this package that it calls.
func (t *translator) findHiddenReads() {
	for _, u := range t.stateUses {
		for v := range u.globals {
			u.input = u.input || v.path != t.pkg.Path() && !t.fixedVar(v)
		}
	}
}

// findOwnHidden does the same for the variables of the package of t that are in no state, for
// its importers: m is its model, which has the constants and the fields of the state.
func (t *translator) findOwnHidden(m *depModel) {
	for _, u := range m.stateUses {
		for v := range u.globals {
			u.input = u.input || v.path == t.pkg.Path() && !t.fixedVar(v) && m.fields[v.name] == ""
		}
	}
}

// fixedVar tells if v has one value for the whole run: the model of its package has
// it as a constant, or no code can write it.
func (t *translator) fixedVar(v globalVar) bool {
	m := t.opts.depModels[v.path]
	return m != nil && (m.consts[v.name] || m.unwritten[v.name])
}

// fieldNames gives the field of Mem of each variable of the package that is one.
func (t *translator) fieldNames() map[string]string {
	out := map[string]string{}
	for _, o := range t.stateFields() {
		out[o.Name()] = t.stateVars[o]
	}
	return out
}

// unwrittenVars gives the variables of the package that no code can write, also if
// the model does not have them.
func (t *translator) unwrittenVars() map[string]bool {
	out := map[string]bool{}
	for _, name := range t.pkg.Scope().Names() {
		if v, ok := t.pkg.Scope().Lookup(name).(*types.Var); ok && t.varWrite(v) == "" {
			out[name] = true
		}
	}
	return out
}
