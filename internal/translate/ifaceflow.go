package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// Values of an interface that the model has no case for (issue #1768).
//
// The model of an interface of the package is a sum of the struct types of the package that
// implement it with value receivers (iface.go). Code that go2lean translates cannot put
// another value in it: the conversion is an error. But code that is left out can, and it can
// give the value to a function with a contract, which is proved only for the cases:
//
//	type L []int
//
//	func (l L) Do() int { return 2 }
//
//	func T() int { // left out
//		...
//		return F(L{1}) // F has a contract for each value of the interface
//	}
//
// So the interface is an error if code that is left out converts to it
//   - a value of a type with no case: a pointer, a type that is not a struct, a generic
//     struct, a type of another package; or
//   - a value of which only an interface type is known, or a type parameter: x.(D), for an
//     x of type any. An interface of the package is known, if it is no error itself.
//
// Two conversions are not at a place with the name of the interface:
//   - the conversion to a type parameter that has the interface as its type argument, as in
//     to[D](x), where the generic function gives x.(T). go2lean does not look into the generic
//     code of the library and of another module, so each one counts there, but for the packages
//     of passesArgs;
//   - a write of the library through the pointer to a variable, as in errors.As(err, &d): a *D
//     that goes to an interface counts.
//
// A conversion whose value nothing gets, as in var _ D = (*L)(nil), is none.
//
// reflect and unsafe can make such a value in other ways. docs/trust.md names them.
//
// Another package can give the interface a value of its own type too. That is no error, and
// docs/trust.md says so: a contract covers the values that the package of the interface makes.

// noCase finds a conversion to the interface it in code that is left out of the model, or in
// a //lean:trusted function, that can give a value with no case. It gives nil if there is none.
func (t *translator) noCase(it *types.TypeName) *ifaceConv {
	t.findConvs()
	seen := map[*types.TypeName]bool{}
	var find func(it *types.TypeName) *ifaceConv
	find = func(it *types.TypeName) *ifaceConv {
		if seen[it] {
			return nil
		}
		seen[it] = true
		for i, c := range t.ifaceConvs[it] {
			if !types.IsInterface(c.from) {
				if !t.isCase(c.from, it) {
					return &t.ifaceConvs[it][i]
				}
				continue
			}
			from := ifaceName(c.from)
			if from == nil || !t.closedName(from) || find(from) != nil {
				return &t.ifaceConvs[it][i]
			}
		}
		return nil
	}
	return find(it)
}

// findConvs fills ifaceConvs and ifaceParams once.
func (t *translator) findConvs() {
	if t.ifaceConvs != nil {
		return
	}
	t.ifaceConvs = map[*types.TypeName][]ifaceConv{}
	t.ifaceParams = map[*types.TypeParam]bool{}
	t.boxedParams = map[*types.TypeParam]bool{}
	t.findIfaceConvs()
	t.findArgConvs()
}

// paramKeys gives the type parameters of the package that are in set (ifaceParams or
// boxedParams), by typeParamKey, for the packages that import it.
func (t *translator) paramKeys(set map[*types.TypeParam]bool) map[string]bool {
	out := map[string]bool{}
	add := func(tps *types.TypeParamList, owner string) {
		for i := range tps.Len() {
			if set[tps.At(i)] {
				out[typeParamKey(owner, i)] = true
			}
		}
	}
	t.eachFunc(func(_ *ast.FuncDecl, fn *types.Func) { add(fn.Type().(*types.Signature).TypeParams(), funcKey(fn)) })
	for _, name := range t.pkg.Scope().Names() {
		if tn, ok := t.pkg.Scope().Lookup(name).(*types.TypeName); ok {
			if n, ok := tn.Type().(*types.Named); ok {
				add(n.TypeParams(), name)
			}
		}
	}
	return out
}

// An ifaceConv is a conversion of a value of type from to an interface.
type ifaceConv struct {
	from types.Type
	at   ast.Node
}

// rejectNoCase reports the conversion c to the interface it at a node.
func (t *translator) rejectNoCase(at ast.Node, it *types.TypeName, c *ifaceConv) {
	t.unsupportedFix(at, "an interface that code left out of the model gives a value that has no case",
		"the interface "+it.Name()+": code that is left out of the model makes a value of it from a "+typeString(c.from, t.qualifier)+", at "+t.filePos(c.at.Pos())+", and the model has a case only for the struct types of the package that implement it with value receivers (issue #1768)",
		"Give the interface only such structs, or make the code translate, or use a struct with function fields.")
}

// ifaceName gives the name of a declared interface type, or nil.
func ifaceName(ty types.Type) *types.TypeName {
	n, ok := types.Unalias(ty).(*types.Named)
	if !ok || !types.IsInterface(n) {
		return nil
	}
	return n.Origin().Obj()
}

// closedName tells if it is an interface of the package, whose model is a sum type.
func (t *translator) closedName(it *types.TypeName) bool {
	return it.Pkg() != nil && it.Pkg() == t.pkg
}

// isCase tells if the model of the interface it has a case for the values of type ty: see
// implsOf.
func (t *translator) isCase(ty types.Type, it *types.TypeName) bool {
	n, ok := types.Unalias(ty).(*types.Named)
	if !ok || n.Obj().Pkg() != it.Pkg() || n.Origin().TypeParams().Len() > 0 || n.Obj().Parent() != it.Pkg().Scope() {
		return false
	}
	_, isStruct := n.Underlying().(*types.Struct)
	return isStruct
}

// anyType is any, which the messages write as any for each version of Go.
var anyType = types.Universe.Lookup("any").Type()

// passesArgs are the packages of the library whose generic code gives only values of a type
// argument that it got. errors.AsType and reflect.TypeAssert make one from an interface.
var passesArgs = map[string]bool{
	"cmp": true, "iter": true, "maps": true, "math/rand/v2": true, "slices": true, "sync": true, "sync/atomic": true,
}

// findArgConvs adds a conversion from any for each interface of the package that is the type
// argument of a type parameter to which generic code converts a value (ifaceParams), and for
// each one behind a pointer that is the type argument of one that generic code converts to an
// interface (boxedParams): as(&d), where as gives its parameter to errors.As.
func (t *translator) findArgConvs() {
	pairs := t.typeArgPairs()
	// in tells if the type parameter of a is in own, or in the set dep of another package.
	in := func(a typeArgPair, own map[*types.TypeParam]bool, dep func(*depModel) map[string]bool) bool {
		p := a.tp.Obj().Pkg()
		if own[a.tp] || p == nil || p == t.pkg {
			return own[a.tp]
		}
		if t.isDep(p) {
			params := dep(t.depModelOfPkg(p))
			return params == nil || params[a.key]
		}
		return !passesArgs[p.Path()]
	}
	made := func(a typeArgPair) bool {
		return in(a, t.ifaceParams, func(m *depModel) map[string]bool { return m.ifaceParams })
	}
	boxed := func(a typeArgPair) bool {
		return in(a, t.boxedParams, func(m *depModel) map[string]bool { return m.boxedParams })
	}
	mark := func(set map[*types.TypeParam]bool, ty types.Type) bool {
		tp, ok := types.Unalias(ty).(*types.TypeParam)
		if !ok || set[tp] {
			return false
		}
		set[tp] = true
		return true
	}
	for changed := true; changed; {
		changed = false
		for _, p := range pairs {
			if made(p) && mark(t.ifaceParams, p.ty) {
				changed = true
			}
			if boxed(p) {
				changed = mark(t.boxedParams, p.ty) || changed
				for _, ty := range pointedIfaces(p.ty) {
					changed = mark(t.ifaceParams, ty) || changed
				}
			}
		}
	}
	add := func(ty types.Type, at ast.Node) {
		if it := ifaceName(ty); it != nil && t.closedName(it) {
			t.ifaceConvs[it] = append(t.ifaceConvs[it], ifaceConv{anyType, at})
		}
	}
	for _, p := range pairs {
		if made(p) {
			add(p.ty, p.at)
		}
		if boxed(p) {
			for _, ty := range pointedIfaces(p.ty) {
				add(ty, p.at)
			}
		}
	}
}

// pointedIfaces gives the interfaces and type parameters to which a value of type ty points,
// also through more pointers, or through the types of its constraint.
func pointedIfaces(ty types.Type) (out []types.Type) {
	seen := map[types.Type]bool{}
	var walk func(ty types.Type)
	walk = func(ty types.Type) {
		if seen[ty] {
			return
		}
		seen[ty] = true
		for _, e := range pointedTo(types.Unalias(ty)) {
			if types.IsInterface(e) { // also a type parameter
				out = append(out, e)
			}
			walk(e)
		}
	}
	walk(ty)
	return out
}

// findIfaceConvs fills ifaceConvs from the code that is not in the model: a declaration that
// nothing with a contract uses can be left out, and the body of a //lean:trusted function is.
//
// A trusted function cannot give or keep a value of the interface (trustediface.go, issue #892), so
// its conversions count only for the interfaces that a function takes that it uses, and for the
// interfaces whose values are converted to one that counts.
func (t *translator) findIfaceConvs() {
	type conv struct {
		to    *types.TypeName
		taken map[*types.TypeName]bool
		ifaceConv
	}
	var private []conv // of trusted functions, for other interfaces
	add := func(to *types.TypeName, c ifaceConv) { t.ifaceConvs[to] = append(t.ifaceConvs[to], c) }
	for _, f := range t.files {
		for _, d := range f.Decls {
			switch d := d.(type) {
			case *ast.FuncDecl:
				if d.Body == nil {
					continue
				}
				sig, _ := t.info.Defs[d.Name].Type().(*types.Signature)
				if docHas(d.Doc, "//lean:trusted") {
					taken := t.ifacesTaken(d.Body)
					t.convsIn(d.Body, sig, func(to *types.TypeName, c ifaceConv) { private = append(private, conv{to, taken, c}) })
				} else if t.scope.skippable(t.info.Defs[d.Name]) {
					t.convsIn(d.Body, sig, add)
				}
			case *ast.GenDecl:
				for _, s := range d.Specs {
					if vs, ok := s.(*ast.ValueSpec); ok && d.Tok == token.VAR && t.scope.skippable(t.info.Defs[vs.Names[0]]) {
						t.convsIn(vs, nil, add)
					}
				}
			}
		}
	}
	from := map[*types.TypeName]bool{} // the interfaces whose values go to one that counts
	for _, cs := range t.ifaceConvs {
		for _, c := range cs {
			from[ifaceName(c.from)] = true
		}
	}
	for changed := true; changed; {
		changed = false
		private = slices.DeleteFunc(private, func(c conv) bool {
			if !c.taken[c.to] && !from[c.to] {
				return false
			}
			add(c.to, c.ifaceConv)
			from[ifaceName(c.from)], changed = true, true
			return true
		})
	}
}

// ifacesTaken gives the interfaces of the package in the parameters of the functions that n
// uses. Another trusted function counts for the interfaces that it can give to such a function.
func (t *translator) ifacesTaken(n ast.Node) map[*types.TypeName]bool {
	trusted := map[*types.Func]*ast.FuncDecl{}
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		if docHas(fd.Doc, "//lean:trusted") {
			trusted[fn] = fd
		}
	})
	taken, seen := map[*types.TypeName]bool{}, map[*types.Func]bool{}
	var look func(n ast.Node)
	params := func(sig *types.Signature) {
		walkFlow(sig.Params(), false, func(ty types.Type, _ bool) bool {
			if it := ifaceName(ty); it != nil {
				taken[it] = true
			}
			return false
		})
	}
	look = func(n ast.Node) {
		ast.Inspect(n, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.CallExpr:
				// A function value, a method of an interface, and a function of another
				// package can run a function with a contract.
				if _, isLit := ast.Unparen(n.Fun).(*ast.FuncLit); isLit || t.info.Types[n.Fun].IsBuiltin() || t.info.Types[n.Fun].IsType() {
					return true // look sees the literal
				}
				if fn := t.callee(n); fn != nil && (trusted[fn.Origin()] != nil || fn.Pkg() != nil && isStdPath(fn.Pkg().Path())) {
					return true
				}
				for _, ty := range termsOf(t.typeOf(n.Fun)) {
					sig, ok := ty.Underlying().(*types.Signature)
					if !ok {
						continue
					}
					if sel, ok := ast.Unparen(n.Fun).(*ast.SelectorExpr); ok {
						// D.Do(x) runs the method that x has.
						if s := t.info.Selections[sel]; s != nil && s.Kind() == types.MethodExpr && types.IsInterface(s.Recv()) {
							sig = s.Obj().Type().(*types.Signature)
						}
					}
					params(sig)
				}
			case *ast.Ident:
				fn, ok := t.info.Uses[n].(*types.Func)
				if !ok || fn.Pkg() != t.pkg {
					return true
				}
				if fd := trusted[fn.Origin()]; fd != nil {
					if !seen[fn.Origin()] && fd.Body != nil {
						seen[fn.Origin()] = true
						look(fd.Body)
					}
					return true
				}
				sig := fn.Type().(*types.Signature)
				params(sig)
				if r := sig.Recv(); r != nil && !types.IsInterface(r.Type()) {
					params(types.NewSignatureType(nil, nil, nil, types.NewTuple(r), nil, false))
				}
			}
			return true
		})
	}
	look(n)
	return taken
}

// convsIn adds the conversions to an interface of the package in n, which is in the body of a
// function with the signature sig: it gives each one to record.
func (t *translator) convsIn(n ast.Node, sig *types.Signature, record func(to *types.TypeName, c ifaceConv)) {
	var add func(from, to types.Type, at ast.Node)
	add = func(from, to types.Type, at ast.Node) {
		if from == nil || to == nil || types.Identical(from, to) {
			return
		}
		if tp, ok := types.Unalias(to).(*types.TypeParam); ok {
			t.ifaceParams[tp] = true
			return
		}
		if types.IsInterface(to) {
			if tp, ok := types.Unalias(from).(*types.TypeParam); ok {
				t.boxedParams[tp] = true
			}
			for _, ty := range pointedIfaces(from) {
				add(anyType, ty, at) // errors.As(err, &d), also for a type parameter
			}
		}
		it := ifaceName(to)
		if it == nil || !t.closedName(it) {
			return
		}
		if b, ok := from.(*types.Basic); ok && b.Kind() == types.UntypedNil {
			return
		}
		record(it, ifaceConv{types.Default(from), at})
	}
	// give adds the conversions of the values es to the types of the places.
	give := func(es []ast.Expr, n int, to func(i int) types.Type) {
		if len(es) == 1 && n != 1 {
			if tup, ok := t.info.Types[es[0]].Type.(*types.Tuple); ok {
				for i := range tup.Len() {
					add(tup.At(i).Type(), to(i), es[0])
				}
				return
			}
		}
		for i, e := range es {
			add(t.info.Types[e].Type, to(i), e)
		}
	}
	blank := map[ast.Expr]bool{} // assertions whose value nothing gets
	place := func(l ast.Expr) types.Type {
		if id, ok := ast.Unparen(l).(*ast.Ident); ok {
			if id.Name == "_" {
				return nil
			}
			if o := t.info.ObjectOf(id); o != nil {
				return o.Type()
			}
		}
		return t.info.Types[l].Type
	}
	ast.Inspect(n, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			s, _ := t.info.Types[n].Type.Underlying().(*types.Signature)
			t.convsIn(n.Body, s, record)
			return false
		case *ast.ReturnStmt:
			if sig != nil {
				give(n.Results, sig.Results().Len(), func(i int) types.Type { return sig.Results().At(i).Type() })
			}
		case *ast.ValueSpec:
			if len(n.Values) == 1 && n.Names[0].Name == "_" {
				blank[ast.Unparen(n.Values[0])] = true
			}
			give(n.Values, len(n.Names), func(i int) types.Type { return place(n.Names[i]) })
		case *ast.AssignStmt:
			if n.Tok != token.ASSIGN && n.Tok != token.DEFINE {
				return true
			}
			if len(n.Rhs) == 1 && len(n.Lhs) > 0 {
				if id, ok := ast.Unparen(n.Lhs[0]).(*ast.Ident); ok && id.Name == "_" {
					blank[ast.Unparen(n.Rhs[0])] = true
				}
			}
			give(n.Rhs, len(n.Lhs), func(i int) types.Type { return place(n.Lhs[i]) })
		case *ast.RangeStmt:
			if n.Tok != token.ASSIGN {
				return true
			}
			for _, ty := range termsOf(types.Unalias(t.typeOf(n.X))) {
				k, v := rangeTypes(ty)
				if n.Key != nil {
					add(k, place(n.Key), n.Key)
				}
				if n.Value != nil {
					add(v, place(n.Value), n.Value)
				}
			}
		case *ast.SendStmt:
			for _, ty := range termsOf(types.Unalias(t.typeOf(n.Chan))) {
				if c, ok := ty.Underlying().(*types.Chan); ok {
					add(t.info.Types[n.Value].Type, c.Elem(), n.Value)
				}
			}
		case *ast.IndexExpr:
			if ty := t.info.Types[n.X].Type; ty != nil {
				for _, ty := range termsOf(types.Unalias(ty)) {
					if m, ok := ty.Underlying().(*types.Map); ok {
						add(t.info.Types[n.Index].Type, m.Key(), n.Index)
					}
				}
			}
		case *ast.CompositeLit:
			t.literalConvs(n, add)
		case *ast.TypeAssertExpr:
			if n.Type != nil && !blank[n] {
				add(t.info.Types[n.X].Type, t.info.Types[n.Type].Type, n)
			}
		case *ast.TypeSwitchStmt:
			as, ok := n.Assign.(*ast.AssignStmt)
			if !ok {
				return true
			}
			x := as.Rhs[0].(*ast.TypeAssertExpr).X
			for _, c := range n.Body.List {
				if c := c.(*ast.CaseClause); len(c.List) == 1 {
					add(t.info.Types[x].Type, t.info.Types[c.List[0]].Type, c.List[0])
				}
			}
		case *ast.CallExpr:
			tv := t.info.Types[n.Fun]
			if tv.IsType() {
				if len(n.Args) == 1 && !blank[n] {
					add(t.info.Types[n.Args[0]].Type, tv.Type, n)
				}
				return true
			}
			// A builtin has the signature of the call: append(ds, L{1}).
			s, ok := types.Type(nil), false
			if tv.Type != nil {
				for _, ty := range termsOf(tv.Type) {
					s, ok = ty.Underlying(), true
				}
			}
			fs, isSig := s.(*types.Signature)
			if !ok || !isSig {
				return true
			}
			ps := fs.Params()
			give(n.Args, ps.Len(), func(i int) types.Type {
				if fs.Variadic() && i >= ps.Len()-1 {
					last := ps.At(ps.Len() - 1).Type()
					if sl, ok := last.Underlying().(*types.Slice); ok && !n.Ellipsis.IsValid() {
						return sl.Elem()
					}
					return last
				}
				if i >= ps.Len() {
					return nil
				}
				return ps.At(i).Type()
			})
		}
		return true
	})
}

// literalConvs calls add for each value in a composite literal.
func (t *translator) literalConvs(c *ast.CompositeLit, add func(from, to types.Type, at ast.Node)) {
	for _, ty := range termsOf(types.Unalias(t.typeOf(c))) {
		if p, ok := ty.Underlying().(*types.Pointer); ok {
			ty = p.Elem() // &T{} written as {} in a slice of *T
		}
		for _, ty := range termsOf(types.Unalias(ty)) {
			t.literalConvsOf(c, ty.Underlying(), add)
		}
	}
}

// literalConvsOf is literalConvs for a literal with the underlying type ty.
func (t *translator) literalConvsOf(c *ast.CompositeLit, ty types.Type, add func(from, to types.Type, at ast.Node)) {
	for i, e := range c.Elts {
		kv, hasKey := e.(*ast.KeyValueExpr)
		if hasKey {
			e = kv.Value
		}
		var to types.Type
		switch u := ty.(type) {
		case *types.Struct:
			if hasKey {
				if id, ok := kv.Key.(*ast.Ident); ok {
					for f := range u.Fields() {
						if f.Name() == id.Name {
							to = f.Type()
						}
					}
				}
			} else if i < u.NumFields() {
				to = u.Field(i).Type()
			}
		case *types.Slice:
			to = u.Elem()
		case *types.Array:
			to = u.Elem()
		case *types.Map:
			to = u.Elem()
			if hasKey {
				add(t.info.Types[kv.Key].Type, u.Key(), kv.Key)
			}
		}
		add(t.info.Types[e].Type, to, e)
	}
}

// rangeTypes gives the types of the key and the value of a range over a value of type ty.
func rangeTypes(ty types.Type) (k, v types.Type) {
	switch u := ty.Underlying().(type) {
	case *types.Slice:
		return types.Typ[types.Int], u.Elem()
	case *types.Array:
		return types.Typ[types.Int], u.Elem()
	case *types.Pointer:
		if a, ok := u.Elem().Underlying().(*types.Array); ok {
			return types.Typ[types.Int], a.Elem()
		}
	case *types.Map:
		return u.Key(), u.Elem()
	case *types.Chan:
		return u.Elem(), nil
	case *types.Signature:
		if u.Params().Len() == 1 {
			if y, ok := u.Params().At(0).Type().Underlying().(*types.Signature); ok {
				if y.Params().Len() > 0 {
					k = y.Params().At(0).Type()
				}
				if y.Params().Len() > 1 {
					v = y.Params().At(1).Type()
				}
			}
		}
	}
	return k, v
}
