package translate

import (
	"fmt"
	"go/ast"
	"go/types"
	"slices"
	"strings"
)

// The size of the arrays in the contract of a //lean:trusted function (issue #1263).
//
// The contract is an axiom about each value of the parameters in the model, and there an
// array is a Slice of any size. So len(t.a) == 4 is true in Go and false in the model for
// a t.a of another size, and a false axiom proves anything. readSizes finds the arrays of
// the call that an ensures or an on_panic reads, and trustedDecl puts their sizes before
// the call, as if //lean:requires len(t.a) == 4 were there.
//
// A read of one element at a constant index in range, such as t.a[3], needs no size: the
// model has a value there for each size. An array that the function writes, or a result,
// needs none either: the axiom says what it is, and does not depend on it.
//
// Two arrays that a contract reads have no condition here, so a read is an error: one in a
// //lean:heap node whose address is not a place at the call (ns[i].a, or r.a for a result r,
// which can be a node from before the call), and one that a function value gives (f()).

// readSizes adds the sizes of the arrays of the call that e reads. c translates e.
func (c *specCtx) readSizes(e ast.Expr) {
	switch e := e.(type) {
	case *ast.ParenExpr:
		c.readSizes(e.X)
	case *ast.UnaryExpr:
		c.readSizes(e.X)
	case *ast.BinaryExpr:
		if isNil(c.info, e.X) || isNil(c.info, e.Y) { // it reads nothing behind the other one
			c.readPlace(e.X, false)
			c.readPlace(e.Y, false)
			return
		}
		c.readSizes(e.X)
		c.readSizes(e.Y)
	case *ast.CallExpr:
		if c.isFuncValue(e) {
			c.readPlace(e, true)
			return
		}
		c.readCall(e)
	case *ast.Ident, *ast.SelectorExpr, *ast.StarExpr, *ast.IndexExpr:
		c.readPlace(e, true)
	}
}

// readCall adds the sizes of the arrays that the call e reads in its arguments.
func (c *specCtx) readCall(e *ast.CallExpr) {
	if c.defFunc(e) != nil {
		// A Lean definition of the user says what it reads of the model.
		for _, a := range e.Args {
			c.readPlace(a, false)
		}
		return
	}
	if id := calleeIdent(e); id != nil && id.Name == "lean_returns" { // it reads no result
		c.readPlace(e.Args[0], false)
		return
	}
	if sel, ok := ast.Unparen(e.Fun).(*ast.SelectorExpr); ok && c.info.Selections[sel] != nil {
		c.readSizes(sel.X)
	}
	old := c.old
	defer func() { c.old = old }()
	if id, ok := ast.Unparen(e.Fun).(*ast.Ident); ok {
		c.old = c.old || id.Name == "lean_old" || id.Name == "len" && c.lenAtPanic(e.Args[0])
	}
	if x := c.lenArg(e); x != nil {
		c.readPlace(x, false)
		return
	}
	for _, a := range e.Args {
		if fl, ok := a.(*ast.FuncLit); ok { // a quantifier
			a = fl.Body.List[0].(*ast.ReturnStmt).Results[0]
		}
		c.readSizes(a)
	}
}

// lenArg gives x for e = len(x), if the len does not need the size of an array: x is no
// array, or call writes Go's constant for it.
func (c *specCtx) lenArg(e *ast.CallExpr) ast.Expr {
	id, ok := ast.Unparen(e.Fun).(*ast.Ident)
	if !ok || c.info.Uses[id] != types.Universe.Lookup("len") {
		return nil
	}
	x := e.Args[0]
	if _, ok := c.info.Types[x].Type.Underlying().(*types.Array); ok && (!c.canMiss(x) || c.present(x) != "") {
		return nil
	}
	return x
}

// readPlace adds the sizes of the arrays that the place e reads: a variable, and fields,
// elements and * of it. whole tells if the contract reads the value of e, and not only
// its len or if it is nil.
func (c *specCtx) readPlace(e ast.Expr, whole bool) {
	sized := whole && typeHasArray(c.f.t.substType(c.info.Types[e].Type), nil)
	base := e // the place up to the first index
	var guards, nodes []ast.Expr
	defer func(old bool) {
		for _, n := range nodes {
			if sized && !c.fromCall(n, old) {
				c.errorf("the contract of a //lean:trusted function reads an array of the node %s, and go2lean cannot give the array its size there: the node is an element or a result, or the function can write its address (issue #1263). Read the elements at constant indexes, or give the node to the function as a parameter", strings.ReplaceAll(types.ExprString(n), "lean_", ""))
				return
			}
		}
	}(c.old)
	for x := e; ; { // from e to the variable
		switch y := ast.Unparen(x).(type) {
		case *ast.IndexExpr:
			c.readSizes(y.Index)
			// Go checks that a constant index of an array is in range.
			if _, ok := c.info.Types[y.X].Type.Underlying().(*types.Array); ok && c.info.Types[y.Index].Value == nil {
				sized = true
			}
			x, base, guards = y.X, y.X, nil
		case *ast.SelectorExpr:
			if c.info.Selections[y] == nil {
				return // a variable of another package
			}
			if _, ok := c.info.Types[y.X].Type.Underlying().(*types.Pointer); ok {
				guards = append(guards, y.X)
			}
			if isHeapPtr(c.info.Types[y.X].Type) {
				nodes = append(nodes, y.X)
			}
			x = y.X
		case *ast.StarExpr:
			guards = append(guards, y.X)
			if isHeapPtr(c.info.Types[y.X].Type) {
				nodes = append(nodes, y.X)
			}
			x = y.X
		case *ast.CallExpr:
			if id, ok := ast.Unparen(y.Fun).(*ast.Ident); !ok || id.Name != "lean_old" {
				if sized && c.isFuncValue(y) {
					c.errorf("the contract of a //lean:trusted function reads an array that the function value %s gives, and go2lean cannot give the array its size there (issue #1263)", types.ExprString(y.Fun))
				}
				c.readCall(y)
				return // the result of a function value
			}
			old := c.old
			c.old = true
			defer func() { c.old = old }()
			x = y.Args[0]
		case *ast.Ident:
			if sized && c.atCall(c.info.Uses[y]) {
				c.addSizes(base, guards)
			}
			return
		default:
			return
		}
	}
}

// isFuncValue tells if e is a call of a function value: a variable or a field.
func (c *specCtx) isFuncValue(e *ast.CallExpr) bool {
	_, ok := c.info.Uses[calleeIdent(e)].(*types.Var)
	return ok
}

// fromCall tells if the place e, a pointer to a node, is a place at the call with the same
// value there: a parameter, a package-level variable, or fields of one, that the function
// does not write. In old(…) it needs only to be a place at the call.
func (c *specCtx) fromCall(e ast.Expr, old bool) bool {
	eff := c.f.t.heapEff[c.f.t.funcObj(c.f.fd)]
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			obj := c.info.Uses[x]
			if _, state := c.f.t.stateVars[obj]; state {
				return old || eff != nil && !eff.vars[obj]
			}
			_, param := c.f.paramNames[obj]
			return param && (old || !slices.Contains(c.f.inout, obj))
		case *ast.SelectorExpr:
			sel := c.info.Selections[x]
			if sel == nil || len(sel.Index()) != 1 {
				return false
			}
			if n := heapPtrElem(c.info.Types[x.X].Type); n != nil && !old {
				if w := n.Obj(); eff == nil || eff.allocs[w] || eff.writes[w]["*"] || eff.writes[w][x.Sel.Name] {
					return false
				}
			}
			e = x.X
		case *ast.StarExpr:
			if n := heapPtrElem(c.info.Types[x.X].Type); n != nil && !old && (eff == nil || eff.touches(n.Obj())) {
				return false
			}
			e = x.X
		case *ast.CallExpr:
			if id, ok := ast.Unparen(x.Fun).(*ast.Ident); !ok || id.Name != "lean_old" {
				return false
			}
			old, e = true, x.Args[0]
		default:
			return false
		}
	}
}

// atCall tells if the contract reads the value of the variable obj from before the call.
// For a package-level variable that changes this is true too: the function can leave it.
func (c *specCtx) atCall(obj types.Object) bool {
	if _, ok := c.f.t.stateVars[obj]; ok {
		return true
	}
	_, param := c.f.paramNames[obj]
	return param && (c.old || !slices.Contains(c.f.inout, obj))
}

// addSizes adds the sizes of the arrays in the place e, at the call. guards are the
// pointers on the way to it: the contract reads nothing behind a nil one.
func (c *specCtx) addSizes(e ast.Expr, guards []ast.Expr) {
	f := c.f
	at := &specCtx{f: f, info: c.info, d: directive{kind: "trusted", pos: c.d.pos}, contract: true,
		heapNow: f.heapName, heapOld: f.heapName}
	for _, s := range at.sizes(at.expr(e).s, c.info.Types[e].Type, nil) {
		a := arraySize{size: strip(s), cond: s}
		for _, g := range guards {
			a.cond = "(" + atom(at.expr(g).s) + " ≠ none → " + a.cond + ")"
		}
		if !slices.Contains(f.sizes, a) {
			f.sizes = append(f.sizes, a)
		}
	}
}

// sizes gives the conditions that each array in the value s of type ty has its size.
func (c *specCtx) sizes(s string, ty types.Type, in []types.Type) []string {
	t := c.f.t
	ty = types.Unalias(t.substType(ty))
	if !typeHasArray(ty, nil) {
		return nil
	}
	if slices.ContainsFunc(in, func(o types.Type) bool { return types.Identical(o, ty) }) {
		c.errorf("a contract of a //lean:trusted function that reads a value of %s, a recursive type with an array in it (issue #1263)", types.TypeString(ty, t.qualifier))
		return nil
	}
	in = append(in, ty)
	var out []string
	elems := func(ty types.Type) {
		i := quantifierName(fmt.Sprintf("i%d", len(in)), s)
		for _, x := range c.sizes("("+atom(s)+".at! "+i+".toNat)", ty, in) {
			out = append(out, "(∀ ("+i+" : Int), ((0 ≤ "+i+") ∧ ("+i+" < ("+atom(s)+".size : Int))) → "+x+")")
		}
	}
	switch u := ty.Underlying().(type) {
	case *types.Array:
		out = append(out, fmt.Sprintf("((%s.size : Int) = %d)", atom(s), u.Len()))
		elems(u.Elem())
	case *types.Slice:
		elems(u.Elem())
	case *types.Pointer:
		for _, x := range c.sizes("("+atom(s)+".getD default)", u.Elem(), in) {
			out = append(out, "("+atom(s)+" ≠ none → "+x+")")
		}
	case *types.Map:
		k := quantifierName(fmt.Sprintf("k%d", len(in)), s)
		for _, x := range append(c.sizes(k, u.Key(), in), c.sizes(t.mapFind(atom(s), k, u, nil), u.Elem(), in)...) {
			out = append(out, "(∀ "+k+", "+atom(s)+".has "+k+" = true → "+x+")")
		}
	case *types.Struct:
		for i := range u.NumFields() {
			if fld := u.Field(i); fld.Name() != "_" && noModelField(ty, fld.Name()) == "" {
				out = append(out, c.sizes(atom(s)+"."+modelField(ty, fld.Name()), fld.Type(), in)...)
			}
		}
	}
	return out
}

// typeHasArray tells if a value of type ty has an array of the model in it, also behind a
// pointer that is not a node of the heap.
func typeHasArray(ty types.Type, in []types.Type) bool {
	if n, ok := types.Unalias(ty).(*types.Named); ok && n.Obj().Pkg() != nil && isStdPath(n.Obj().Pkg().Path()) {
		return false
	}
	if slices.ContainsFunc(in, func(o types.Type) bool { return types.Identical(o, ty) }) {
		return false
	}
	in = append(in, ty)
	switch u := ty.Underlying().(type) {
	case *types.Array:
		return true
	case *types.Slice:
		return typeHasArray(u.Elem(), in)
	case *types.Pointer:
		return !isHeapPtr(ty) && typeHasArray(u.Elem(), in)
	case *types.Map:
		return typeHasArray(u.Key(), in) || typeHasArray(u.Elem(), in)
	case *types.Struct:
		for i := range u.NumFields() {
			if typeHasArray(u.Field(i).Type(), in) {
				return true
			}
		}
	}
	return false
}

// arraySize is the condition that an array of the call has its size. cond has it only for
// pointers on the way to the array that are not nil.
type arraySize struct{ size, cond string }

// withSizes gives the conditions before the call, with the sizes that they do not have.
func (f *funcCtx) withSizes(requires []string) []string {
	if len(f.sizes) == 0 {
		return requires
	}
	has := map[string]bool{}
	for _, r := range f.required {
		has[r()] = true
	}
	for _, a := range f.sizes {
		if !has[a.size] && !has[strip(a.cond)] {
			requires = append(requires, a.cond)
		}
	}
	return requires
}
