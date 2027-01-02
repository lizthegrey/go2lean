package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// A struct with a field that does not translate (issue #1789).
//
// The model of the struct has the other fields. It does not have that one, the omitted
// field: a comment in the model, and a note of gen, name it. In Go the field is there, so each
// place where Go can see its value, or make something from it, is an error. The model would
// say there that two values are equal, or that two calls give the same result, and Go can
// see the difference. In this file, "such a type" has an omitted field in it at any depth:
// also behind a pointer, in an element, in a type argument, or in the type of a parameter or
// a result of a function type.
//
// What is refused (the numbers are those of the review on #1789):
//
//   - the field by its name: a read, a write, its address, a key of a literal. Also in a
//     contract;
//   - a literal of the struct with no keys, which sets each field;
//   - == and != of two values of such a type, a switch on one, and a map with such a key (2);
//   - a conversion of a value of such a type to an interface (3), and an assertion or a case
//     of a type switch to such a type (4): fmt, errors.As, reflect and == of two interfaces
//     can see the field;
//   - such a type as a type argument (5): in the generic code the type is only T, and it can
//     compare two values, or give them to a function value. Also each expression whose type
//     has such a type argument, as the field b of type box[S] in h.b.M(): no code names S there;
//   - a value of such a type as an argument, a receiver or a result of code that the model
//     has only as a function of its arguments, or does not have: a //lean:trusted function, a
//     function value, a method of an interface, a function of the standard library or of
//     another module (1). A call of a function that the model has is right, as its body has
//     these rules too;
//   - such a type in a //lean:def function, and in each call in a contract other than old and
//     len: its Lean text can compare two values (2);
//   - a package-level variable of such a type that changes, a //lean:heap node with such a
//     type in it (7).
//
// A concurrent program needs no rule (issue #1853). Its model has the fields from the Go types, and
// no code of it (sys*.go, system.go) reads the structures or the omitted fields. A field whose type
// it does not have is an error where the program reads, writes, copies or compares it.
//
// A copy of a struct, a literal with keys and the zero value need no rule: Go copies the
// field, or it is zero, and the model does not name it.
//
// A struct keeps being left out as a whole, as before, if the field is embedded, blank, or
// has a type of sync, sync/atomic, context, a channel, a //lean:heap node or unsafe.Pointer in
// it, if the struct is such a node, or if it implements an interface of the package: the model has
// a case for each struct that does, and == and a type switch see the whole value. A pointer that
// implements the interface has no case (implsOf), and each place that makes it a value of one is
// an error. For error, a pointer counts too.

// omitField tells if the model of the struct tn can leave out its field f, whose type does
// not translate. structDecl handles an embedded and a blank field before.
func (t *translator) omitField(tn *types.TypeName, f *types.Var) bool {
	if heapNamed(tn.Type()) != nil || t.opts.Lib || t.depNode(f.Type()) != nil || guardsType(f.Type(), map[types.Type]bool{}) {
		return false
	}
	if types.Implements(types.NewPointer(tn.Type()), errorIface()) { // also if the struct does
		return false
	}
	for _, name := range t.pkg.Scope().Names() {
		if o, ok := t.pkg.Scope().Lookup(name).(*types.TypeName); ok && !o.IsAlias() && !isGenericType(o) {
			if i, ok := o.Type().Underlying().(*types.Interface); ok && i.IsMethodSet() && i.NumMethods() > 0 && types.Implements(tn.Type(), i) {
				return false
			}
		}
	}
	return true
}

// selfNamed gives the first named type in ty that contains itself, and for which the package
// has no model (containsItself): edges, for type edges []edge and type edge struct{ next edges }.
// The error for it is at its own declaration, and not at a field of that type. It does not
// look into a struct, whose model leaves out such a field itself.
func (t *translator) selfNamed(ty types.Type) *types.Named {
	seen := map[types.Type]bool{}
	var in func(ty types.Type) *types.Named
	tuple := func(vs *types.Tuple) *types.Named {
		for v := range vs.Variables() {
			if n := in(v.Type()); n != nil {
				return n
			}
		}
		return nil
	}
	in = func(ty types.Type) *types.Named {
		ty = types.Unalias(ty)
		if seen[ty] {
			return nil
		}
		seen[ty] = true
		if n, ok := ty.(*types.Named); ok {
			for a := range n.TypeArgs().Types() {
				if s := in(a); s != nil {
					return s
				}
			}
			if n.Obj().Pkg() != t.pkg {
				return nil
			}
			switch n.Underlying().(type) {
			case *types.Slice, *types.Array, *types.Map, *types.Signature:
				if t.containsItself(n.Underlying()) {
					return n
				}
			case *types.Struct:
				return nil
			}
		}
		switch u := ty.Underlying().(type) {
		case *types.Pointer:
			return in(u.Elem())
		case *types.Slice:
			return in(u.Elem())
		case *types.Array:
			return in(u.Elem())
		case *types.Map:
			if n := in(u.Key()); n != nil {
				return n
			}
			return in(u.Elem())
		case *types.Signature:
			if n := tuple(u.Params()); n != nil {
				return n
			}
			return tuple(u.Results())
		}
		return nil
	}
	return in(ty)
}

// omitNamed tells if the model of the struct tn leaves out its field f because of the name of
// the type of f (selfNamed). It needs no translation, so the scope can use it: the struct does
// not need the declaration of that type. structDecl refuses an embedded and a blank field first.
func (t *translator) omitNamed(tn *types.TypeName, f *types.Var) bool {
	if raw, _ := rawField(tn.Type(), f.Name()); raw {
		return false
	}
	return (t.selfNamed(f.Type()) != nil || t.fieldIface(f.Type())) && t.omitField(tn, f)
}

// fieldIface tells if ty has an interface of the package in it, other than behind the name of another
// type. leanType refuses it in a struct, so the model leaves out the field, and the struct does not
// need the declaration of the interface.
func (t *translator) fieldIface(ty types.Type) bool {
	ty = types.Unalias(ty)
	if t.ifaceOf(ty) != nil {
		return true
	}
	switch u := ty.(type) {
	case *types.Pointer:
		return t.fieldIface(u.Elem())
	case *types.Slice:
		return t.fieldIface(u.Elem())
	case *types.Array:
		return t.fieldIface(u.Elem())
	case *types.Map:
		return t.fieldIface(u.Key()) || t.fieldIface(u.Elem())
	}
	return false
}

// omittedField tells if omitNamed is true for the fields that the line n of the struct s
// declares, or if the model has their array (selfslice.go), which does not need the name of
// their type either. They have one type.
func (t *translator) omittedField(s *ast.TypeSpec, n ast.Node) bool {
	f, ok := n.(*ast.Field)
	if !ok || len(f.Names) == 0 {
		return false
	}
	tn, _ := t.info.Defs[s.Name].(*types.TypeName)
	st, ok := s.Type.(*ast.StructType)
	if tn == nil || !ok || !slices.Contains(st.Fields.List, f) {
		return false
	}
	v, ok := t.info.Defs[f.Names[0]].(*types.Var)
	if !ok {
		return false
	}
	raw, _ := rawField(tn.Type(), v.Name())
	return raw || t.omitNamed(tn, v)
}

// guardsType tells if ty has a type in it that other rules look for, and that must not become
// an omitted field which they do not see: the types of concurrent code, a //lean:heap node,
// whose writes are in the state of a package, and unsafe.Pointer.
func guardsType(ty types.Type, seen map[types.Type]bool) bool {
	ty = types.Unalias(ty)
	if seen[ty] {
		return false
	}
	seen[ty] = true
	if b, ok := ty.Underlying().(*types.Basic); ok {
		return b.Kind() == types.UnsafePointer
	}
	if heapNamed(ty) != nil {
		return true
	}
	if n, ok := ty.(*types.Named); ok {
		if p := n.Obj().Pkg(); p != nil && (p.Path() == "sync" || p.Path() == "sync/atomic" || p.Path() == "context") {
			return true
		}
		for a := range n.TypeArgs().Types() {
			if guardsType(a, seen) {
				return true
			}
		}
	}
	switch u := ty.Underlying().(type) {
	case *types.Chan:
		return true
	case *types.Struct:
		for f := range u.Fields() {
			if guardsType(f.Type(), seen) {
				return true
			}
		}
	case *types.Pointer:
		return guardsType(u.Elem(), seen)
	case *types.Slice:
		return guardsType(u.Elem(), seen)
	case *types.Array:
		return guardsType(u.Elem(), seen)
	case *types.Map:
		return guardsType(u.Key(), seen) || guardsType(u.Elem(), seen)
	case *types.Signature:
		for _, vs := range []*types.Tuple{u.Params(), u.Results()} {
			for v := range vs.Variables() {
				if guardsType(v.Type(), seen) {
					return true
				}
			}
		}
	}
	return false
}

// omitsField tells if the model of the struct type ty leaves out its field.
func (t *translator) omitsField(ty types.Type, field string) bool {
	n, ok := types.Unalias(ty).(*types.Named)
	return ok && t.omittedFields(n)[field] != ""
}

// omittedFields gives the omitted fields of the struct type n with the reasons, by name: of a
// type of this package, or of another package of the program.
func (t *translator) omittedFields(n *types.Named) map[string]string {
	obj := n.Obj()
	switch {
	case obj.Pkg() == nil:
		return nil
	case obj.Pkg() == t.pkg:
		return t.omitted[obj.Name()]
	case t.isDep(obj.Pkg()):
		return t.depModelOf(obj).omitted[obj.Name()]
	}
	return nil
}

// hasOmitted tells if ty has an omitted field in it, at any depth (see above).
func (t *translator) hasOmitted(ty types.Type) bool {
	return ty != nil && t.omittedIn(ty, map[types.Type]bool{})
}

func (t *translator) omittedIn(ty types.Type, seen map[types.Type]bool) bool {
	ty = types.Unalias(ty)
	if seen[ty] {
		return false
	}
	seen[ty] = true
	in := func(ty types.Type) bool { return t.omittedIn(ty, seen) }
	if n, ok := ty.(*types.Named); ok {
		if len(t.omittedFields(n)) > 0 {
			return true
		}
		for a := range n.TypeArgs().Types() {
			if in(a) {
				return true
			}
		}
	}
	switch u := ty.Underlying().(type) {
	case *types.Struct:
		for f := range u.Fields() {
			if in(f.Type()) {
				return true
			}
		}
	case *types.Pointer:
		return in(u.Elem())
	case *types.Slice:
		return in(u.Elem())
	case *types.Array:
		return in(u.Elem())
	case *types.Chan:
		return in(u.Elem())
	case *types.Map:
		return in(u.Key()) || in(u.Elem())
	case *types.Signature:
		for v := range u.Params().Variables() {
			if in(v.Type()) {
				return true
			}
		}
		for v := range u.Results().Variables() {
			if in(v.Type()) {
				return true
			}
		}
	case *types.Interface:
		// A value of an interface of the package can be one of its implementations, and the
		// model has a case for each.
		if n, ok := ty.(*types.Named); ok && u.NumMethods() > 0 && u.IsMethodSet() {
			if it := t.ifaceOf(n); it != nil {
				for _, im := range t.implsOf(it) {
					if in(im.Type()) {
						return true
					}
				}
			}
		}
		for m := range u.Methods() {
			if in(m.Type()) {
				return true
			}
		}
	}
	return false
}

// omittedMapKey tells if ty has a map in it whose key has an omitted field.
func (t *translator) omittedMapKey(ty types.Type, seen map[types.Type]bool) bool {
	ty = types.Unalias(ty)
	if ty == nil || seen[ty] {
		return false
	}
	seen[ty] = true
	switch u := ty.Underlying().(type) {
	case *types.Struct:
		for f := range u.Fields() {
			if t.omittedMapKey(f.Type(), seen) {
				return true
			}
		}
	case *types.Pointer:
		return t.omittedMapKey(u.Elem(), seen)
	case *types.Slice:
		return t.omittedMapKey(u.Elem(), seen)
	case *types.Array:
		return t.omittedMapKey(u.Elem(), seen)
	case *types.Map:
		return t.hasOmitted(u.Key()) || t.omittedMapKey(u.Elem(), seen)
	}
	return false
}

// omittedUse is a place in the code or in a contract that sees an omitted field.
type omittedUse struct {
	at   ast.Node
	what string
}

// omittedUses gives the places in n that see an omitted field, with the types of info. sig is the
// type of the function that n is, or nil.
func (t *translator) omittedUses(n ast.Node, info *types.Info, sig *types.Signature) []omittedUse {
	var out []omittedUse
	add := func(at ast.Node, what string) { out = append(out, omittedUse{at, what}) }
	shown := func(ty types.Type) string { return types.TypeString(ty, t.qualifier) }
	// convert is for a value e that Go converts to the type to.
	convert := func(e ast.Expr, to types.Type) {
		from := info.TypeOf(e)
		if to == nil || from == nil || !types.IsInterface(to) || isTypeParam(to) || types.Identical(from, to) {
			return
		}
		if tu, ok := from.(*types.Tuple); ok {
			for v := range tu.Variables() {
				if t.hasOmitted(v.Type()) {
					add(e, "a value of type "+shown(v.Type())+" as an interface")
				}
			}
		} else if t.hasOmitted(from) {
			add(e, "a value of type "+shown(from)+" as an interface")
		}
	}
	// path adds the omitted fields that the selection of index from ty goes through.
	path := func(at ast.Node, ty types.Type, index []int, last bool) {
		for i, k := range index {
			if p, ok := ty.Underlying().(*types.Pointer); ok {
				ty = p.Elem()
			}
			st, ok := ty.Underlying().(*types.Struct)
			if !ok || i == len(index)-1 && !last {
				return
			}
			f := st.Field(k)
			if named, ok := types.Unalias(ty).(*types.Named); ok {
				if why := t.omittedFields(named)[f.Name()]; why != "" {
					add(at, "the field "+f.Name()+" of "+shown(ty)+", which the model leaves out ("+why+")")
				}
			}
			ty = f.Type()
		}
	}
	// results gives the results that a return statement gives: of the function or the literal.
	var walk func(n ast.Node, sig *types.Signature)
	walk = func(n ast.Node, sig *types.Signature) {
		ast.Inspect(n, func(n ast.Node) bool {
			if e, ok := n.(ast.Expr); ok {
				if tv, ok := info.Types[e]; ok && tv.Type != nil && t.omittedMapKey(tv.Type, map[types.Type]bool{}) {
					add(e, "a map with a key of a type with an omitted field ("+shown(tv.Type)+")")
					return false
				}
				if a := t.omittedInstance(info.TypeOf(e)); a != nil {
					add(e, "a value of the generic type "+shown(info.TypeOf(e))+", with the type argument "+shown(a)+", which has an omitted field")
					return false
				}
			}
			switch n := n.(type) {
			case *ast.FuncLit:
				lit, _ := info.TypeOf(n).(*types.Signature)
				walk(n.Body, lit)
				return false
			case *ast.SelectorExpr:
				if sel := info.Selections[n]; sel != nil {
					path(n.Sel, sel.Recv(), sel.Index(), sel.Kind() == types.FieldVal)
				}
			case *ast.Ident:
				if inst, ok := info.Instances[n]; ok {
					t.omittedArgs(n, inst.TypeArgs, add)
				}
			case *ast.BinaryExpr:
				if n.Op == token.EQL || n.Op == token.NEQ {
					for _, e := range []ast.Expr{n.X, n.Y} {
						if !isNil(info, n.X) && !isNil(info, n.Y) && t.hasOmitted(info.TypeOf(e)) {
							add(n, "a comparison of two values of type "+shown(info.TypeOf(e)))
							break
						}
					}
				}
			case *ast.SwitchStmt:
				if n.Tag != nil && t.hasOmitted(info.TypeOf(n.Tag)) {
					add(n.Tag, "a switch on a value of type "+shown(info.TypeOf(n.Tag)))
				}
				for _, c := range n.Body.List {
					for _, e := range c.(*ast.CaseClause).List {
						// switch x { case s: } with an x of type any is x == s.
						if n.Tag != nil && !isNil(info, e) && t.hasOmitted(info.TypeOf(e)) {
							add(e, "a case of a switch with a value of type "+shown(info.TypeOf(e)))
						}
					}
				}
			case *ast.TypeAssertExpr:
				if n.Type != nil && t.hasOmitted(info.TypeOf(n.Type)) {
					add(n, "a type assertion to "+shown(info.TypeOf(n.Type)))
				}
			case *ast.TypeSwitchStmt:
				for _, c := range n.Body.List {
					for _, e := range c.(*ast.CaseClause).List {
						if t.hasOmitted(info.TypeOf(e)) {
							add(e, "a case of a type switch for "+shown(info.TypeOf(e)))
						}
					}
				}
			case *ast.CompositeLit:
				t.omittedLit(n, info, add, convert)
			case *ast.AssignStmt:
				if len(n.Lhs) == len(n.Rhs) {
					for i, l := range n.Lhs {
						convert(n.Rhs[i], info.TypeOf(l))
					}
				} else if tu, ok := info.TypeOf(n.Rhs[0]).(*types.Tuple); ok {
					for i, l := range n.Lhs {
						if to := info.TypeOf(l); to != nil && types.IsInterface(to) && t.hasOmitted(tu.At(i).Type()) && !types.IsInterface(tu.At(i).Type()) {
							add(l, "a value of type "+shown(tu.At(i).Type())+" as an interface")
						}
					}
				}
			case *ast.ValueSpec:
				for i, v := range n.Values {
					if len(n.Values) == len(n.Names) && info.Defs[n.Names[i]] != nil {
						convert(v, info.Defs[n.Names[i]].Type())
					} else if n.Type != nil {
						convert(v, info.TypeOf(n.Type))
					}
				}
			case *ast.SendStmt:
				if ch, ok := info.TypeOf(n.Chan).Underlying().(*types.Chan); ok {
					convert(n.Value, ch.Elem())
				}
			case *ast.IndexExpr:
				if m, ok := underlying(info.TypeOf(n.X)).(*types.Map); ok {
					convert(n.Index, m.Key())
				}
			case *ast.RangeStmt:
				if n.Tok == token.ASSIGN {
					// for k, v = range m, with a v of type any.
					k, v := rangeTypes(info.TypeOf(n.X))
					for _, p := range []struct {
						e  ast.Expr
						ty types.Type
					}{{n.Key, k}, {n.Value, v}} {
						if p.e == nil || p.ty == nil || info.TypeOf(p.e) == nil {
							continue // not there, or _
						}
						if to := info.TypeOf(p.e); types.IsInterface(to) && !types.Identical(p.ty, to) && t.hasOmitted(p.ty) {
							add(p.e, "a value of type "+shown(p.ty)+" as an interface")
						}
					}
				}
				if f, ok := underlying(info.TypeOf(n.X)).(*types.Signature); ok && t.hasOmitted(f) {
					add(n.X, "a range over a function with a value of type "+shown(f))
				}
			case *ast.ReturnStmt:
				if sig != nil {
					for i, r := range n.Results {
						if len(n.Results) == sig.Results().Len() {
							convert(r, sig.Results().At(i).Type())
						} else if tu, ok := info.TypeOf(r).(*types.Tuple); ok {
							for k := range tu.Len() {
								if types.IsInterface(sig.Results().At(k).Type()) && !types.IsInterface(tu.At(k).Type()) && t.hasOmitted(tu.At(k).Type()) {
									add(r, "a value of type "+shown(tu.At(k).Type())+" as an interface")
								}
							}
						}
					}
				}
			case *ast.CallExpr:
				t.omittedCall(n, info, add, convert)
			}
			return true
		})
	}
	walk(n, sig)
	return out
}

// underlying is ty.Underlying, or nil for a nil type.
func underlying(ty types.Type) types.Type {
	if ty == nil {
		return nil
	}
	return ty.Underlying()
}

// omittedLit adds the places of a literal: a field by its key, a struct with no keys, and the
// elements that become an interface.
func (t *translator) omittedLit(n *ast.CompositeLit, info *types.Info, add func(ast.Node, string), convert func(ast.Expr, types.Type)) {
	ty := info.TypeOf(n)
	if ty == nil {
		return
	}
	if p, ok := ty.Underlying().(*types.Pointer); ok {
		ty = p.Elem() // &T{…} with the type left out, in a literal of []*T
	}
	value := func(e ast.Expr) ast.Expr {
		if kv, ok := e.(*ast.KeyValueExpr); ok {
			return kv.Value
		}
		return e
	}
	switch u := ty.Underlying().(type) {
	case *types.Struct:
		var omitted map[string]string
		if named, ok := types.Unalias(ty).(*types.Named); ok {
			omitted = t.omittedFields(named)
		}
		for i, e := range n.Elts {
			kv, ok := e.(*ast.KeyValueExpr)
			if !ok {
				if len(omitted) > 0 && i == 0 {
					add(n, "a literal of "+types.TypeString(ty, t.qualifier)+" with no keys, which sets the field that the model leaves out")
				}
				if i < u.NumFields() {
					convert(e, u.Field(i).Type())
				}
				continue
			}
			id, ok := kv.Key.(*ast.Ident)
			if !ok {
				continue
			}
			if why := omitted[id.Name]; why != "" {
				add(kv, "the field "+id.Name+" of "+types.TypeString(ty, t.qualifier)+", which the model leaves out ("+why+")")
			}
			for f := range u.Fields() {
				if f.Name() == id.Name {
					convert(kv.Value, f.Type())
				}
			}
		}
	case *types.Slice:
		for _, e := range n.Elts {
			convert(value(e), u.Elem())
		}
	case *types.Array:
		for _, e := range n.Elts {
			convert(value(e), u.Elem())
		}
	case *types.Map:
		for _, e := range n.Elts {
			if kv, ok := e.(*ast.KeyValueExpr); ok {
				convert(kv.Key, u.Key())
				convert(kv.Value, u.Elem())
			}
		}
	}
}

// omittedArgs adds the type arguments with an omitted field.
func (t *translator) omittedArgs(at ast.Node, args *types.TypeList, add func(ast.Node, string)) {
	for a := range args.Types() {
		if t.hasOmitted(a) {
			add(at, "the type argument "+types.TypeString(a, t.qualifier)+", with an omitted field")
		}
	}
}

// omittedInstance gives a type argument with an omitted field of ty, or of what ty points
// to, or nil. An expression can have such a type where no code names it: b is a field of type
// box[S], and in h.b.M() the method M of box[T] gets S as T.
func (t *translator) omittedInstance(ty types.Type) types.Type {
	for ty != nil {
		ty = types.Unalias(ty)
		if n, ok := ty.(*types.Named); ok {
			for a := range n.TypeArgs().Types() {
				if t.hasOmitted(a) {
					return a
				}
			}
		}
		p, ok := ty.(*types.Pointer)
		if !ok {
			return nil
		}
		ty = p.Elem()
	}
	return nil
}

// omittedCall adds the places of a call: an argument that becomes an interface, and a value of
// a type with an omitted field that goes to code that the model does not translate, or comes
// from it.
func (t *translator) omittedCall(n *ast.CallExpr, info *types.Info, add func(ast.Node, string), convert func(ast.Expr, types.Type)) {
	fun := ast.Unparen(n.Fun)
	tv := info.Types[fun]
	if tv.IsType() {
		if len(n.Args) == 1 {
			convert(n.Args[0], tv.Type)
			// T(s) for another struct type: the two can omit different fields (6).
			if from := info.TypeOf(n.Args[0]); from != nil && !types.Identical(from, tv.Type) && (t.hasOmitted(from) || t.hasOmitted(tv.Type)) {
				add(n, "a conversion of a value of type "+types.TypeString(from, t.qualifier)+" to "+types.TypeString(tv.Type, t.qualifier))
			}
		}
		return
	}
	if tv.IsBuiltin() {
		if id := identOf(fun); id != nil && (id.Name == "panic" || id.Name == "print" || id.Name == "println") {
			for _, a := range n.Args {
				if t.hasOmitted(info.TypeOf(a)) {
					add(a, "an argument of "+id.Name+" of type "+types.TypeString(info.TypeOf(a), t.qualifier))
				}
			}
		}
		if id := identOf(fun); id != nil && id.Name == "delete" && len(n.Args) == 2 {
			if m, ok := underlying(info.TypeOf(n.Args[0])).(*types.Map); ok {
				convert(n.Args[1], m.Key())
			}
		}
		if id := identOf(fun); id != nil && id.Name == "append" && len(n.Args) > 1 && !n.Ellipsis.IsValid() {
			if s, ok := underlying(info.TypeOf(n.Args[0])).(*types.Slice); ok {
				for _, a := range n.Args[1:] {
					convert(a, s.Elem())
				}
			}
		}
		return
	}
	sig, ok := underlying(info.TypeOf(fun)).(*types.Signature)
	if !ok {
		return
	}
	param := func(i int) types.Type {
		switch last := sig.Params().Len() - 1; {
		case sig.Variadic() && i >= last:
			s := sig.Params().At(last).Type()
			if sl, ok := s.Underlying().(*types.Slice); ok && !n.Ellipsis.IsValid() {
				return sl.Elem()
			}
			return s
		case i <= last:
			return sig.Params().At(i).Type()
		}
		return nil
	}
	sees := t.hasOmitted(sig)
	for i, a := range n.Args {
		convert(a, param(i))
		sees = sees || t.hasOmitted(info.TypeOf(a))
	}
	if tu, ok := info.TypeOf(n).(*types.Tuple); ok {
		for v := range tu.Variables() {
			sees = sees || t.hasOmitted(v.Type())
		}
	} else {
		sees = sees || t.hasOmitted(info.TypeOf(n))
	}
	var fn *types.Func
	for e := fun; ; {
		switch x := e.(type) {
		case *ast.IndexExpr:
			e = ast.Unparen(x.X)
			continue
		case *ast.IndexListExpr:
			e = ast.Unparen(x.X)
			continue
		}
		if id := identOf(e); id != nil {
			fn, _ = info.Uses[id].(*types.Func)
		}
		break
	}
	what := "a call of a function value"
	if fn != nil {
		what = "a call of " + fn.Name()
		recv := fn.Type().(*types.Signature).Recv()
		if recv != nil {
			sees = sees || t.hasOmitted(recv.Type())
		}
		if (fn.Pkg() == t.pkg || fn.Pkg() != nil && t.isDep(fn.Pkg())) && (recv == nil || !types.IsInterface(recv.Type())) {
			return // the model has its body, or it is //lean:trusted, which checkOmittedFunc refuses
		}
	} else if sel, ok := fun.(*ast.SelectorExpr); ok && info.Selections[sel] != nil {
		sees = sees || t.hasOmitted(info.TypeOf(sel.X))
	}
	if sees {
		add(n, what+", which gets or gives a value of a type with an omitted field: the model has that code only as a function of its arguments, and the field is not one of them")
	}
}

const omittedWhat = "a place that sees a field that the model of its struct leaves out"

// rejectOmitted records the error for a place that sees an omitted field.
func (t *translator) rejectOmitted(u omittedUse) {
	t.unsupportedFix(u.at, omittedWhat, u.what+" (issue #1789)",
		"The struct has a field that go2lean has no model for, so this place is not supported. Use the other fields, or give the code the fields that it needs")
}

// checkOmitted rejects each place in the declaration node that sees an omitted field.
func (t *translator) checkOmitted(node ast.Node) {
	var sig *types.Signature
	if fd, ok := node.(*ast.FuncDecl); ok {
		if fn, ok := t.info.Defs[fd.Name].(*types.Func); ok {
			sig = fn.Type().(*types.Signature)
			if docHas(fd.Doc, "//lean:trusted") {
				for _, p := range append(allParams(sig), slices.Collect(sig.Results().Variables())...) {
					if t.hasOmitted(p.Type()) {
						t.rejectOmitted(omittedUse{fd, "a //lean:trusted function with a parameter, a receiver or a result of type " + types.TypeString(p.Type(), t.qualifier) + ": the model has it only as a function of its arguments, and the field that is left out is not one of them"})
						break
					}
				}
				return // the model has no body
			}
		}
	}
	for _, u := range t.omittedUses(node, t.info, sig) {
		t.rejectOmitted(u)
	}
}

// checkOmittedState rejects a //lean:heap node with an omitted field in it, a package-level
// variable that changes with one, and a //lean:def function that gets or gives one. It runs
// after the structs are translated, and omits are known.
func (t *translator) checkOmittedState() {
	for _, d := range t.scope.decls {
		if t.scope.dropped[d.obj] {
			continue
		}
		switch obj := d.obj.(type) {
		case *types.TypeName:
			if heapTagged(obj) && t.hasOmitted(obj.Type()) {
				t.rejectOmitted(omittedUse{d.node, "the //lean:heap type " + obj.Name() + ", with a type with an omitted field in it"})
			}
		case *types.Var:
			if _, changes := t.stateVars[obj]; (changes || t.initWritten[obj]) && t.hasOmitted(obj.Type()) {
				t.rejectOmitted(omittedUse{d.node, "the package-level variable " + obj.Name() + ", which changes, of type " + types.TypeString(obj.Type(), t.qualifier)})
			}
		}
	}
	for _, d := range t.leanDefs {
		if t.hasOmitted(d.obj.Type()) || slices.ContainsFunc(allParams(d.obj.Type().(*types.Signature)), func(p *types.Var) bool { return t.hasOmitted(p.Type()) }) {
			t.rejectOmitted(omittedUse{d.fd, "the //lean:def function " + d.obj.Name() + ", with a value of a type with an omitted field"})
		}
	}
}

// omittedSpec gives the error for a contract e, with the types of info, that sees an omitted
// field, or "".
func (t *translator) omittedSpec(e ast.Expr, info *types.Info) string {
	why := ""
	ast.Inspect(e, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		if !ok || why != "" {
			return why == ""
		}
		if id := identOf(ast.Unparen(c.Fun)); id != nil && (id.Name == "lean_old" || id.Name == "len" || id.Name == "cap") {
			return true
		}
		for _, a := range c.Args {
			if _, lit := a.(*ast.FuncLit); !lit && t.hasOmitted(info.TypeOf(a)) {
				why = "a call with a value of type " + types.TypeString(info.TypeOf(a), t.qualifier)
			}
		}
		if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && info.Selections[sel] != nil && t.hasOmitted(info.TypeOf(sel.X)) {
			why = "a call of a method of a value of type " + types.TypeString(info.TypeOf(sel.X), t.qualifier)
		}
		return why == ""
	})
	if why == "" {
		if us := t.omittedUses(e, info, nil); len(us) > 0 {
			why = us[0].what
		}
	}
	if why == "" {
		return ""
	}
	return fmt.Sprintf("%s: the type has a field that the model leaves out, and the contract would not see it (issue #1789)", why)
}

// omittedNames gives the omitted fields of the package for the note of gen, sorted:
// T.f (the reason).
func (t *translator) omittedNames() []string {
	var out []string
	for tn, fs := range t.omitted {
		if obj := t.pkg.Scope().Lookup(tn); obj != nil && t.scope.dropped[obj] {
			continue
		}
		for f, why := range fs {
			out = append(out, tn+"."+f+" ("+why+")")
		}
	}
	slices.Sort(out)
	return out
}

// oneLine gives the first line of the message of an error, for the reason of a field.
func oneLine(e *Error) string {
	msg, _, _ := strings.Cut(e.Msg, "\n")
	return strings.TrimPrefix(msg, "unsupported: ")
}
