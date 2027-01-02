package translate

import (
	"go/ast"
	"go/types"
	"maps"
	"slices"
	"strings"
)

// Methods that code of another package calls through the library (issue #1667).
//
// A function of another package can give a value to the library, which calls a method
// of it: json.Marshal calls MarshalJSON. The model of that package has the methods
// that it sees, and not those of a package that imports it. For the methods that fmt
// calls, crossReject has a guard. The model of the package knows the names of all the
// methods that its //lean:trusted functions can call (stateUse.hidden; the model of another
// function shows what it calls), so a call that gives it a value with one of them is an
// error, if the method does something that a function of
// the model does not show: a use of a variable, an input, a write of its receiver.

// crossCalls gives the names of the methods that fn, a function of pkg, can call on a
// value whose type pkg does not see. If fn is nil, it is each function of pkg, and if
// pkg is nil too, each function of the packages that this one imports.
func (t *translator) crossCalls(pkg *types.Package, fn *types.Func) map[string]bool {
	names := map[string]bool{}
	pkgs := []*types.Package{pkg}
	if pkg == nil {
		pkgs = t.programImports()
	}
	for _, p := range pkgs {
		uses := t.depModelOfPkg(p).stateUses
		if fn != nil {
			u := uses[funcKey(fn.Origin())]
			if u == nil {
				return map[string]bool{anyMethod: true} // it has no body, or go2lean cannot read it
			}
			return u.hidden
		}
		for _, u := range uses {
			maps.Copy(names, u.hidden)
		}
	}
	return names
}

// fmtCalls are the methods that crossReject checks for each call.
var fmtCalls = []string{"Error", "Format", "GoString", "String"}

const readsInput = "it reads an input"

// hiddenEffect tells what a method with the use u does that the model of a function of
// another package does not show, or "".
func hiddenEffect(u *stateUse) string {
	switch {
	case u == nil:
		return "go2lean does not see its body"
	case u.uses:
		return "it uses a variable that changes, or the heap"
	case u.input:
		return readsInput
	case u.late:
		return "it can run code after it returns"
	case u.held, u.thrown, u.recv&(usedWrite|opaqueWrite) != 0:
		return "it can write memory that other code has"
	}
	return ""
}

// crossMethod gives a method of the program that code of pkg can call on a value of
// type ty through a name of calls, and that has a hidden effect, with the reason. pkg
// does not see the type of the method (seesPackage).
func (t *translator) crossMethod(ty types.Type, pkg *types.Package, calls map[string]bool) (method, why string) {
	if len(calls) == 0 {
		return "", ""
	}
	open := opensType(ty, map[types.Type]bool{})
	holds := map[*types.TypeName]bool{}
	if !open {
		namedIn(ty, map[types.Type]bool{}, holds)
	}
	check := func(p *types.Package, key string, u *stateUse, input bool) {
		recv, name, ok := strings.Cut(key, ".")
		if !ok || !canCall(calls, name) || slices.Contains(fmtCalls, name) {
			return
		}
		if tn, _ := p.Scope().Lookup(recv).(*types.TypeName); !open && tn != nil && !holds[tn] {
			return
		}
		w := hiddenEffect(u)
		if w == "" && input {
			w = readsInput
		}
		if w != "" && (method == "" || key < method) {
			method, why = key, w
		}
	}
	for fn, u := range t.stateUses {
		check(t.pkg, funcKey(fn), u, t.inputs[fn])
	}
	for _, p := range t.programImports() {
		if t.seesPackage(pkg, p) {
			continue
		}
		m := t.depModelOfPkg(p)
		for key, u := range m.stateUses {
			check(p, key, u, m.inputs[key])
		}
	}
	return method, why
}

// namedIn adds to out the named types that a value of type ty has in it, or that code
// with a value of the type can make.
func namedIn(ty types.Type, seen map[types.Type]bool, out map[*types.TypeName]bool) {
	ty = types.Unalias(ty)
	if seen[ty] {
		return
	}
	seen[ty] = true
	switch u := ty.(type) {
	case *types.Named:
		out[u.Origin().Obj()] = true
		for a := range u.TypeArgs().Types() {
			namedIn(a, seen, out) // the code can make one: var x T
		}
		namedIn(u.Underlying(), seen, out)
	case *types.Pointer:
		namedIn(u.Elem(), seen, out)
	case *types.Slice:
		namedIn(u.Elem(), seen, out)
	case *types.Array:
		namedIn(u.Elem(), seen, out)
	case *types.Chan:
		namedIn(u.Elem(), seen, out)
	case *types.Map:
		namedIn(u.Key(), seen, out)
		namedIn(u.Elem(), seen, out)
	case *types.Tuple:
		for i := range u.Len() {
			namedIn(u.At(i).Type(), seen, out)
		}
	case *types.Struct:
		for i := range u.NumFields() {
			namedIn(u.Field(i).Type(), seen, out)
		}
	}
}

// crossMethodReject records the error if fn (see crossCalls), code of pkg that gets a
// value of type ty as what, can call a method that has an effect. In the body of a
// function with //lean:trusted there is no error: findStateUses counts the method for
// the function, so its model shows that the state can change.
func (t *translator) crossMethodReject(at ast.Node, ty types.Type, callee, what string, pkg *types.Package, fn *types.Func) bool {
	if t.trustedBody {
		return false
	}
	m, why := t.crossMethod(ty, pkg, t.crossCalls(pkg, fn))
	if m == "" {
		return false
	}
	t.unsupportedFix(at, "a value with a method that code of another package can call through the library",
		what+" of "+callee+" has the type "+types.TypeString(ty, t.qualifier)+", and that code can call the method "+m+" ("+why+"), for example through a function of the library such as json.Marshal. The model of the call does not run the method, so an effect of it is lost (issue #1667)",
		"Pass a value of a type that has no such method, or make the call in a function of this package with //lean:trusted.")
	return true
}

// givesMethods tells if the package has a method that code of another package of the
// program could call (crossMethod).
func (t *translator) givesMethods() bool {
	if len(t.programImports()) == 0 {
		return false
	}
	found := false
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		found = found || fd.Recv != nil && !slices.Contains(fmtCalls, fn.Name())
	})
	return found
}

// neverPrints tells if fn, a function of another package, cannot print a value whose type
// its package does not see, and cannot keep it for a later call: it calls no method of an
// interface and gives no interface to the library, calls no function value, uses no state of
// its package, writes no memory of a package-level variable, and runs no code after it
// returns. A value that it gives back, puts in memory of the caller, or panics with is
// checked where other code gets it: a print of this package, a call of another package, or
// the state of a function with //lean:trusted (findStateUses).
func (t *translator) neverPrints(fn *types.Func) bool {
	if fn == nil {
		return false
	}
	u := t.depModelOf(fn).stateUses[funcKey(fn.Origin())]
	return u != nil && !u.uses && !u.held && !u.late && !u.funcs && len(u.dynamic) == 0
}

// crossClosed is crossReject for the receiver at, of a type that holds no interface: each
// type in it, or in its type arguments, that pkg does not see counts. The code need not
// write such a type: d.G[Bad] of d.Mk(Bad{}).
func (t *translator) crossClosed(at ast.Node, ty types.Type, callee string, pkg *types.Package, fn *types.Func) {
	holds := map[*types.TypeName]bool{}
	namedIn(ty, map[types.Type]bool{}, holds)
	var tns []*types.TypeName
	for tn := range holds {
		if tn.Pkg() != nil && !isStdPath(tn.Pkg().Path()) && !t.seesPackage(pkg, tn.Pkg()) {
			tns = append(tns, tn)
		}
	}
	slices.SortFunc(tns, func(a, b *types.TypeName) int { return strings.Compare(a.Id(), b.Id()) })
	for _, tn := range tns {
		if t.crossReject(at, tn.Type(), callee, "a type in the receiver", pkg, fn) ||
			t.crossReject(at, types.NewPointer(tn.Type()), callee, "a pointer to a type in the receiver", pkg, fn) {
			return
		}
	}
}
