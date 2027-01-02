package translate

import (
	"go/ast"
	"go/types"
	"slices"
)

// checkSortLess rejects, in a function whose contract or whose deferred
// recover permits a panic, a use of a function whose model can panic where Go
// returns, and a use of a function that reaches one: a contract could prove a
// false postcondition.
//
// With each of //lean:may_panic, //lean:on_panic and a deferred recover, that
// is time.Unix: its model panics for an instant that is out of the range of
// the model, and Go returns a time.
//
// With //lean:on_panic and a deferred recover, it is also a sort with a less
// or cmp function (issue #668). The model does not know what the slice is
// after a panic in the sort: Go has done a part of it. With //lean:may_panic
// alone, a sort is accepted: the models (Std.sortSlice, Std.sortSliceStable
// and the sorts of slices) call the function on each pair of elements, and Go
// only on the pairs that its algorithm compares, but if one of the calls
// panics, the result of the model is opaque (partialSort in
// lean/Go2Lean/Funcs.lean). So a proof does not know if the sort panics, and
// if it returns, it knows only that the result is a permutation.
func (f *funcCtx) checkSortLess() {
	t := f.t
	why := t.toleratesPanic(f.fd)
	if why == "" {
		return
	}
	after := t.readsAfterPanic(f.fd)
	for _, s := range t.lessSorts(f.fd.Body) {
		if s.name == "time.Unix" {
			t.unsupportedFix(s.node, "a use of time.Unix in a function with "+why,
				"the model of time.Unix panics for an instant that is out of its range, and Go returns a time, so "+why+" would let a contract prove a false postcondition",
				"Call it in a function without "+why+", with a //lean:requires line that bounds the seconds, or use time.UnixMilli")
			continue
		}
		if after == "" {
			continue
		}
		t.unsupportedFix(s.node, "a call of "+s.name+" with a less or cmp function in a function with "+after,
			"the model of "+s.name+" calls the less or cmp function on each pair of elements, but Go calls it only on the pairs that it compares, so the model does not know if the sort panics or what the slice is after a panic, and "+after+" would let a contract prove a false postcondition (issue #668)",
			"Move the sort into a function without "+after+": its proof shows that no call of the less or cmp function panics")
	}
	t.sortTainted()
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		for _, u := range t.capUsesIn(n) {
			if t.unixReaches(u) {
				t.unsupportedFix(n, "a use of "+u.Name()+" in a function with "+why+", which reaches time.Unix",
					u.Name()+" (or a function that it uses) calls time.Unix; the model of time.Unix panics for an instant that is out of its range, and Go returns a time, so "+why+" would let a contract prove a false postcondition",
					"Do not use it in a function with "+why)
				break
			}
			if after != "" && t.sortReaches(u) {
				t.unsupportedFix(n, "a use of "+u.Name()+" in a function with "+after+", which reaches a sort with a less or cmp function",
					u.Name()+" (or a function that it uses) sorts with a less or cmp function; the model of a sort calls that function on each pair of elements, but Go calls it only on the pairs that it compares, so the model does not know if the sort panics or what the slice is after a panic, and "+after+" would let a contract prove a false postcondition (issue #668)",
					"Do not use it in a function with "+after)
				break
			}
		}
		return true
	})
}

// readsAfterPanic gives why code or a contract can see the state of fd after
// a panic, for an error message, or "": it has a //lean:on_panic line or a
// deferred recover. A function with //lean:may_panic can have them too, and
// toleratesPanic does not say so.
func (t *translator) readsAfterPanic(fd *ast.FuncDecl) string {
	if docHas(fd.Doc, "//lean:on_panic") {
		return "//lean:on_panic"
	}
	if t.recoverDefer(fd) != nil {
		return "a deferred recover"
	}
	return ""
}

// lessSortFuncs are the sorts whose model calls the less or cmp function on
// each pair of elements (checkPairs in lean/Go2Lean/Funcs.lean). sort.Sort
// and sort.Stable call the Less method of their argument. time.Unix is not a
// sort, but its model can panic where Go returns.
var lessSortFuncs = map[string]bool{
	"time.Unix":  true,
	"sort.Slice": true, "sort.SliceStable": true, "sort.Sort": true, "sort.Stable": true,
	"slices.SortFunc": true, "slices.SortStableFunc": true,
	"slices.SortedFunc": true, "slices.SortedStableFunc": true,
}

// lessSort is a use of a function of lessSortFuncs.
type lessSort struct {
	node ast.Node
	name string // sort.Slice
}

// lessSorts gives the uses in n of a function of lessSortFuncs, called or
// not, except a call of sort.Sort or sort.Stable on a value of
// sort.IntSlice, sort.StringSlice or sort.Float64Slice (or sort.Reverse of
// one), whose Less cannot panic.
func (t *translator) lessSorts(n ast.Node) []lessSort {
	var out []lessSort
	safe := map[*ast.Ident]bool{}
	ast.Inspect(n, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.CallExpr:
			if id := identOf(ast.Unparen(n.Fun)); id != nil && len(n.Args) == 1 && t.stdSortSafe(n.Args[0]) {
				if name := t.lessSortName(id); name == "sort.Sort" || name == "sort.Stable" {
					safe[id] = true
				}
			}
		case *ast.Ident:
			if name := t.lessSortName(n); name != "" && !safe[n] {
				out = append(out, lessSort{n, name})
			}
		}
		return true
	})
	return out
}

// lessSortName gives the name of the function of lessSortFuncs that id
// uses, or "".
func (t *translator) lessSortName(id *ast.Ident) string {
	fn, ok := t.info.Uses[id].(*types.Func)
	if !ok || fn.Pkg() == nil || fn.Pkg() == t.pkg {
		return ""
	}
	if sig, ok := fn.Type().(*types.Signature); ok && sig.Recv() != nil {
		return ""
	}
	name := fn.Pkg().Path() + "." + fn.Name()
	if !lessSortFuncs[name] {
		return ""
	}
	return name
}

// stdSortSafe tells whether e, the argument of sort.Sort, is of type
// sort.IntSlice, sort.StringSlice or sort.Float64Slice, or sort.Reverse of
// one of these: their Less cannot panic.
func (t *translator) stdSortSafe(e ast.Expr) bool {
	e = ast.Unparen(e)
	if c, ok := e.(*ast.CallExpr); ok && len(c.Args) == 1 && t.isSortReverse(c.Fun) {
		return t.stdSortSafe(c.Args[0])
	}
	n, ok := types.Unalias(t.typeOf(e)).(*types.Named)
	if !ok || n.Obj().Pkg() == nil || n.Obj().Pkg().Path() != "sort" {
		return false
	}
	switch n.Obj().Name() {
	case "IntSlice", "StringSlice", "Float64Slice":
		return true
	}
	return false
}

// sortTainted computes, once, the functions of the package that reach a sort
// that lessSorts finds (sortTaint), and those that reach time.Unix (unixTaint).
// See taintFrom.
func (t *translator) sortTainted() {
	if t.sortTaint != nil {
		return
	}
	has := func(unix bool) func(ast.Node) bool {
		return func(n ast.Node) bool {
			return slices.ContainsFunc(t.lessSorts(n), func(s lessSort) bool { return (s.name == "time.Unix") == unix })
		}
	}
	t.sortTaint = t.taintFrom(has(false), func(u types.Object) bool { return t.sortDepTaint(u, false) })
	t.unixTaint = t.taintFrom(has(true), func(u types.Object) bool { return t.sortDepTaint(u, true) })
}

// sortReaches tells whether the declaration u reaches a sort that lessSorts
// finds.
func (t *translator) sortReaches(u types.Object) bool {
	if u.Pkg() != nil && u.Pkg() != t.pkg {
		return t.sortDepTaint(u, false)
	}
	return t.sortTaint[u]
}

// unixReaches tells whether the declaration u reaches time.Unix.
func (t *translator) unixReaches(u types.Object) bool {
	if u.Pkg() != nil && u.Pkg() != t.pkg {
		return t.sortDepTaint(u, true)
	}
	return t.unixTaint[u]
}

// sortDepTaint tells whether u, a function of another package of the
// program, reaches a sort that lessSorts finds, or time.Unix.
func (t *translator) sortDepTaint(u types.Object, unix bool) bool {
	f, ok := u.(*types.Func)
	if !ok || !t.isDep(u.Pkg()) {
		return false
	}
	m := t.depModelOf(f)
	taint := m.sortTaint
	if unix {
		taint = m.unixTaint
	}
	return m.err == nil && taint[funcKey(f)]
}
