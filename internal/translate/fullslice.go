package translate

import (
	"fmt"
	"go/ast"
	"go/types"
)

// A slice with no room past its length.
//
// Go permits s[lo:hi] with hi up to cap(s). The model has no capacity, so for
// len(s) < hi it stops with GoError.pastLen, which no contract permits. After
//
//	s = s[:len(s):len(s)]
//
// the capacity of s is its length, and Go panics there. A function that recovers, or
// that has //lean:on_panic, can use that panic (Slice.within).
//
// Two kinds of variables are such a slice at each of their uses:
//
//   - A variable with that statement in the outermost block of its function, if
//     nothing names it before, and nothing else assigns it or takes its address.
//   - A parameter of a function that is not exported and not a method, if nothing
//     assigns it or takes its address, and each use of the function in the package is a
//     call that gives it such a slice.
//
// A write of an element does not change the capacity.

// findFullSlices finds them, in t.fullSlices. A label can run the statements in
// another order: lowerJumps made loops of most of them, and a function with a goto that
// is left has none of the first kind.
func (t *translator) findFullSlices() {
	t.fullSlices = map[types.Object]bool{}
	type param struct {
		fn types.Object
		k  int
	}
	params := map[param]types.Object{}
	for _, file := range t.files {
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body == nil {
				continue
			}
			for i, st := range fd.Body.List {
				if v, full := t.selfSlice(st); full && !hasGoto(fd.Body) && t.setOnce(fd, v, st) && !t.usesIn(fd.Body.List[:i], v) {
					t.fullSlices[v] = true
				}
			}
			fn, _ := t.info.Defs[fd.Name].(*types.Func)
			if fn == nil || fd.Recv != nil || fd.Name.IsExported() {
				continue
			}
			sig := fn.Signature()
			for k := range sig.Params().Len() {
				if p := sig.Params().At(k); isSliceType(p.Type()) && !(sig.Variadic() && k == sig.Params().Len()-1) && t.setOnce(fd, p, nil) {
					params[param{fn, k}] = p
				}
			}
		}
	}
	// Each parameter that is left is one, if the others are: a call that a function
	// makes with its own parameter follows from the calls of that function.
	calls := t.callsByName()
	for _, p := range params {
		t.fullSlices[p] = true
	}
	for changed := true; changed; {
		changed = false
		for q, p := range params {
			if !t.fullSlices[p] {
				continue
			}
			ok := len(calls[q.fn]) > 0
			for _, c := range calls[q.fn] {
				ok = ok && c != nil && q.k < len(c.Args) && t.isFullSlice(c.Args[q.k])
			}
			if !ok {
				delete(t.fullSlices, p)
				changed = true
			}
		}
	}
}

// isFullSlice tells if e is a variable of findFullSlices, or a part x[i:] of one: a part
// with no upper bound ends where x and its capacity end.
func (t *translator) isFullSlice(e ast.Expr) bool {
	if se, ok := ast.Unparen(e).(*ast.SliceExpr); ok && se.High == nil {
		return t.isFullSlice(se.X)
	}
	id, ok := ast.Unparen(e).(*ast.Ident)
	return ok && t.fullSlices[t.info.Uses[id]]
}

// callsByName gives the calls of each function of the package, and nil for a use of it
// that is not a call.
func (t *translator) callsByName() map[types.Object][]*ast.CallExpr {
	calls := map[types.Object][]*ast.CallExpr{}
	called := map[*ast.Ident]*ast.CallExpr{}
	for _, file := range t.files {
		ast.Inspect(file, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.CallExpr:
				if id, ok := calledExpr(n).(*ast.Ident); ok {
					called[id] = n
				}
			case *ast.Ident:
				if fn, ok := t.info.Uses[n].(*types.Func); ok && fn.Pkg() == t.pkg {
					calls[fn.Origin()] = append(calls[fn.Origin()], called[n])
				}
			}
			return true
		})
	}
	return calls
}

// setOnce tells if nothing in fd but the statement self assigns v or takes its address.
func (t *translator) setOnce(fd *ast.FuncDecl, v types.Object, self ast.Stmt) bool {
	ok := true
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if n == nil || n == self {
			return false
		}
		switch n := n.(type) {
		case *ast.AssignStmt, *ast.IncDecStmt, *ast.RangeStmt, *ast.UnaryExpr:
			ok = ok && !t.assignsVar(n, v)
		case *ast.SelectorExpr:
			// A method of a slice type can have a pointer to it.
			if s := t.info.Selections[n]; s != nil && s.Kind() != types.FieldVal && t.isUseOf(n.X, v) {
				ok = false
			}
		}
		return ok
	})
	return ok
}

// usesIn tells if a statement of list uses v.
func (t *translator) usesIn(list []ast.Stmt, v types.Object) bool {
	found := false
	for _, st := range list {
		ast.Inspect(st, func(n ast.Node) bool {
			id, ok := n.(*ast.Ident)
			found = found || ok && t.info.Uses[id] == v
			return !found
		})
	}
	return found
}

// upperBound gives bound, the upper bound of the slice expression se on the slice x.
// If the slice has no room past its length, Go panics if the bound is more.
func (f *funcCtx) upperBound(se *ast.SliceExpr, bound ast.Expr, x string) string {
	hi := atom(f.intIndex(bound))
	if !f.t.isFullSlice(se.X) || f.t.isLenOf(bound, se.X) || f.t.isZeroConst(bound) {
		return hi
	}
	return fmt.Sprintf("(← %s.within %s)", x, hi)
}
