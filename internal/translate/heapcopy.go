package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// Copies of a node as a value, in code that the model leaves out (issue #1763).
//
// A copy of a //lean:heap node has the slices and the maps of the node, so two nodes have one
// memory. copiesNode finds *p. A variable, a field or an element can have a node in it too:
// c := w, for a struct w with a node, a[1] = a[0], a range, slices.Clone(a).

// copiesValue tells if n gives a copy of a value that has a node with memory in it. A literal and
// the result of a call are new values, which the code only moves.
func (t *translator) copiesValue(b *bodyFlow, n ast.Node) bool {
	switch n := n.(type) {
	case *ast.SelectorExpr, *ast.IndexExpr, *ast.StarExpr:
		return t.copiesPlace(b, n.(ast.Expr))
	case *ast.Ident:
		switch o := t.info.Uses[n].(type) {
		case *types.Var:
			return t.copiesPlace(b, n)
		case *types.Func:
			return t.movesNodes(n, o) || t.copiesError(b, n, o)
		case *types.Builtin:
			c, ok := b.outer(n).(*ast.CallExpr)
			// append can move the elements to new memory, and the first one still has them.
			return ok && (o.Name() == "append" || o.Name() == "copy") && len(c.Args) > 0 && t.copied(elemOf(t.typeOf(c.Args[0])))
		}
	case *ast.CallExpr:
		// [1]T(s) copies the elements of the slice s.
		if !t.info.Types[n.Fun].IsType() || len(n.Args) != 1 {
			return false
		}
		_, isArray := t.typeOf(n).Underlying().(*types.Array)
		_, isSlice := t.typeOf(n.Args[0]).Underlying().(*types.Slice)
		return isArray && isSlice && t.copied(t.typeOf(n))
	case *ast.TypeAssertExpr:
		return n.Type != nil && t.copied(t.typeOf(n.Type)) // the interface still has the value
	case *ast.CaseClause:
		v, ok := t.info.Implicits[n].(*types.Var)
		return ok && t.copied(v.Type())
	case *ast.RangeStmt:
		id, _ := n.Value.(*ast.Ident)
		return n.Value != nil && (id == nil || id.Name != "_") && t.copied(elemOf(t.typeOf(n.X)))
	case *ast.FuncDecl:
		sig := t.funcObj(n).Signature()
		// Each call of a method with a value receiver has a copy, also a call through a pointer or
		// an interface, or by the library.
		r := sig.Recv()
		return t.keepsResult(b, sig) || r != nil && t.copied(r.Type()) && !b.endsAtReturn(r)
	case *ast.FuncLit:
		sig, ok := t.typeOf(n).Underlying().(*types.Signature)
		return ok && t.keepsResult(b, sig)
	case *ast.ForStmt:
		// Each iteration has a copy of the variable of the loop.
		as, ok := n.Init.(*ast.AssignStmt)
		return ok && as.Tok == token.DEFINE && slices.ContainsFunc(as.Lhs, func(l ast.Expr) bool {
			o := t.info.ObjectOf(l.(*ast.Ident))
			return o != nil && t.copied(o.Type())
		})
	}
	return false
}

// copiesPlace tells if the code around the place e copies its value, and the value has a node
// with memory in it.
func (t *translator) copiesPlace(b *bodyFlow, e ast.Expr) bool {
	ty := t.typeOf(e)
	if tup, ok := ty.(*types.Tuple); ok && tup.Len() > 0 {
		ty = tup.At(0).Type() // v, ok := m[k]
	}
	if tv, ok := t.info.Types[e]; ok && !tv.IsValue() || !t.copied(ty) {
		return false
	}
	is := func(x ast.Expr) bool { return ast.Unparen(x) == e }
	if id, ok := e.(*ast.Ident); ok {
		v := t.info.Uses[id].(*types.Var)
		ret, isReturn := b.outer(e).(*ast.ReturnStmt)
		inReturn := func(id *ast.Ident) bool { return ret.Pos() <= id.Pos() && id.Pos() < ret.End() }
		if b.isZero(v) || isReturn && v != t.funcObj(b.fd).Signature().Recv() && b.endsAtReturn(v) &&
			!slices.ContainsFunc(b.uses[v], func(o *ast.Ident) bool { return o != id && inReturn(o) }) {
			return false
		}
	}
	switch p := b.outer(e).(type) {
	case *ast.SelectorExpr:
		if p.Sel == e {
			return false // the place is p
		}
		s := t.info.Selections[p]
		if s == nil || s.Kind() == types.FieldVal {
			return false // a field: see copiesPlace for p
		}
		// A method with a value receiver, maybe of an embedded field.
		recv := s.Obj().Type().(*types.Signature).Recv().Type()
		_, isPtr := types.Unalias(recv).(*types.Pointer)
		return !isPtr && !types.IsInterface(recv)
	case *ast.UnaryExpr:
		return p.Op != token.AND
	case *ast.IndexExpr:
		return !is(p.X)
	case *ast.SliceExpr:
		return !is(p.X)
	case *ast.RangeStmt:
		return false // see copiesValue
	case *ast.KeyValueExpr:
		if is(p.Key) {
			_, isStruct := t.typeOf(b.parent[p].(ast.Expr)).Underlying().(*types.Struct)
			return !isStruct // else the name of a field
		}
	case *ast.AssignStmt:
		if slices.ContainsFunc(p.Lhs, is) {
			return false
		}
		if i := slices.IndexFunc(p.Rhs, is); i >= 0 {
			id, ok := p.Lhs[i].(*ast.Ident)
			return !ok || id.Name != "_"
		}
	}
	return true
}

// endsAtReturn tells if nothing can use the local variable v after the function returned: no code
// takes its address, also with a slice of an array or a method, and no function literal has it. A
// return of v then moves its value.
func (b *bodyFlow) endsAtReturn(v *types.Var) bool {
	t := b.t
	if isGlobalVar(v) || v.Pos() < b.fd.Pos() || v.Pos() >= b.fd.End() {
		return false
	}
	return !slices.ContainsFunc(b.uses[v], func(id *ast.Ident) bool {
		for n := b.parent[id]; n != nil; n = b.parent[n] {
			if lit, ok := n.(*ast.FuncLit); ok && (v.Pos() < lit.Pos() || v.Pos() >= lit.End()) {
				return true
			}
		}
		for e := ast.Expr(id); ; {
			switch p := b.outer(e).(type) {
			case *ast.SelectorExpr:
				if s := t.info.Selections[p]; s == nil || s.Kind() != types.FieldVal {
					return true
				}
				e = p
			case *ast.IndexExpr:
				if ast.Unparen(p.X) != e {
					return false
				}
				e = p
			case *ast.SliceExpr:
				return ast.Unparen(p.X) == e
			case *ast.UnaryExpr:
				return p.Op == token.AND
			default:
				return false
			}
		}
	})
}

// keepsResult tells if other code can have the variable of a named result with a node in it after
// the return, which gives the caller a copy.
func (t *translator) keepsResult(b *bodyFlow, sig *types.Signature) bool {
	return slices.ContainsFunc(slices.Collect(sig.Results().Variables()), func(r *types.Var) bool {
		return r.Name() != "" && r.Name() != "_" && t.copied(r.Type()) && !b.endsAtReturn(r)
	})
}

// copied is valueNode, also for a type with a type parameter in it, with no pointer, if generic code
// of the package has an instance with a node as a value.
func (t *translator) copied(ty types.Type) bool {
	return t.valueNode(ty) || hasParam(ty) && t.nodeInstance()
}

// hasParam tells if a value of type ty has in it, with no pointer, a value of a type parameter.
func hasParam(ty types.Type) bool {
	if ty == nil {
		return false
	}
	if isTypeParam(ty) {
		return true
	}
	switch u := ty.Underlying().(type) {
	case *types.Array:
		return hasParam(u.Elem())
	case *types.Struct:
		for f := range u.Fields() {
			if hasParam(f.Type()) {
				return true
			}
		}
	}
	return false
}

// nodeInstance tells if the package has an instance of its own generic code with a type argument
// that has a node as a value in it. movesNodes looks at the instances of other code.
func (t *translator) nodeInstance() bool {
	if t.nodeInst == nil {
		found := false
		for id, in := range t.info.Instances {
			if o := t.info.Uses[id]; o != nil && o.Pkg() == t.pkg {
				found = found || slices.ContainsFunc(slices.Collect(in.TypeArgs.Types()), t.holdsValueNode)
			}
		}
		t.nodeInst = &found
	}
	return *t.nodeInst
}

// copiesError tells if id is errors.As, and the library can copy a node out of an error: into the
// variable that the target points to.
func (t *translator) copiesError(b *bodyFlow, id *ast.Ident, fn *types.Func) bool {
	if fn.FullName() != "errors.As" {
		return false
	}
	var n ast.Node = id
	if sel, ok := b.parent[id].(*ast.SelectorExpr); ok {
		n = sel
	}
	if c, ok := b.outer(n).(*ast.CallExpr); ok && identOf(ast.Unparen(c.Fun)) == id && len(c.Args) == 2 {
		if p, ok := t.typeOf(c.Args[1]).Underlying().(*types.Pointer); ok {
			return t.copied(p.Elem())
		}
	}
	// The type of the target does not show.
	if slices.ContainsFunc(t.methodTypes(), func(m methodType) bool { return t.valueNode(m.ty) && m.implements(errorIface()) }) {
		return true
	}
	for _, p := range append(t.programImports(), t.pkg) {
		for _, name := range p.Scope().Names() {
			tn, ok := p.Scope().Lookup(name).(*types.TypeName)
			if ok && !types.IsInterface(tn.Type()) && t.valueNode(tn.Type()) && types.Implements(tn.Type(), errorIface()) {
				return true
			}
		}
	}
	return false
}

// argHasNode tells if the type argument ty can have a node as a value in it.
func (t *translator) argHasNode(ty types.Type) bool { return t.holdsValueNode(ty) || t.copied(ty) }

// movesNodes tells if the function fn, which id names, gets a value with a node in it in a type
// parameter: the code of fn can copy the value, and does not name the type. For a function of
// another package of the program, a type argument with such a value is enough: it can have the
// value in an any. So is one for a function of the standard library: errors.AsType. nodeInstance is for
// the functions of this package.
func (t *translator) movesNodes(id *ast.Ident, fn *types.Func) bool {
	sig, _ := fn.Type().(*types.Signature)
	other := fn.Pkg() != nil && fn.Pkg() != t.pkg && !t.isStd(fn)
	if r := sig.Recv(); r != nil && other {
		ty := r.Type()
		if p, ok := types.Unalias(ty).(*types.Pointer); ok {
			ty = p.Elem()
		}
		if n, ok := types.Unalias(ty).(*types.Named); ok && slices.ContainsFunc(slices.Collect(n.TypeArgs().Types()), t.argHasNode) {
			return true
		}
	}
	if in, ok := t.info.Instances[id]; ok {
		if (other || t.isStd(fn) && fn.FullName() != "reflect.TypeFor") && slices.ContainsFunc(slices.Collect(in.TypeArgs.Types()), t.argHasNode) {
			return true
		}
		sig, _ = in.Type.(*types.Signature)
	} else if fn.Origin() == fn {
		return false // not generic
	}
	return sig != nil && slices.ContainsFunc(allParams(sig), func(p *types.Var) bool { return t.holdsValueNode(p.Type()) })
}

// valueNode tells if a value of type ty has in it, with no pointer, a node that has a slice, a map
// or the like.
func (t *translator) valueNode(ty types.Type) bool {
	if ty == nil || isTypeParam(ty) {
		return false
	}
	if t.nodeStruct(ty) {
		return copyShares(ty)
	}
	switch u := ty.Underlying().(type) {
	case *types.Array:
		return t.valueNode(u.Elem())
	case *types.Struct:
		for f := range u.Fields() {
			if t.valueNode(f.Type()) {
				return true
			}
		}
	}
	return false
}

// holdsValueNode is valueNode, also for a node in a slice, a map or a channel, or behind a
// pointer to a value that is no node: see copiesNode for *p.
func (t *translator) holdsValueNode(ty types.Type) bool {
	seen := map[types.Type]bool{}
	var holds func(ty types.Type) bool
	holds = func(ty types.Type) bool {
		if ty = types.Unalias(ty); ty == nil || seen[ty] || isTypeParam(ty) {
			return false
		}
		seen[ty] = true
		if t.valueNode(ty) {
			return true
		}
		switch u := ty.Underlying().(type) {
		case *types.Pointer:
			return !t.nodePtr(ty) && holds(u.Elem())
		case *types.Slice:
			return holds(u.Elem())
		case *types.Array:
			return holds(u.Elem())
		case *types.Chan:
			return holds(u.Elem())
		case *types.Map:
			return holds(u.Key()) || holds(u.Elem())
		case *types.Struct:
			for f := range u.Fields() {
				if holds(f.Type()) {
					return true
				}
			}
		case *types.Signature:
			return slices.ContainsFunc(slices.Concat(slices.Collect(u.Params().Variables()), slices.Collect(u.Results().Variables())), func(v *types.Var) bool { return holds(v.Type()) })
		}
		return false
	}
	return holds(ty)
}
