package translate

import (
	"go/ast"
	"go/types"
	"maps"
	"slices"
	"strings"
)

// checkNodeConversions rejects a marked type if code of the package converts a pointer to
// another type with the same fields to a pointer to it (#1730):
//
//	func F() int {
//		p := &a{}
//		return f(p, (*b)(p))
//	}
//
// The model has a store for each marked type, so for f a *a and a *b are never one node. The
// translation has an error for the conversion, but F can be left out of the model, and it
// calls f all the same. So the error is at the type b, which each proof about its nodes needs.
//
// The first type need not be marked: (*b)((*plain)(p)). That is no error if b is the only
// marked type with these fields, since each node with them is then in the store of b:
//
//	type FreeList FreeListG[Item] // google/btree
//
// But the pointer can also be one to a part of a node, or of a package-level variable:
// (*b)(&p.in), where p.in has the fields of b.
//
// The place can be in a package that imports the one with the conversion, so each package asks
// again for the conversions of the packages that it imports.
//
// If b is a type of another package, the error is at the package clause of the file: an error
// in F would go with F.
//
// A pointer to a plain type is a value in the model. A caller that is left out must not give a
// function two names for one value, and a node and a plain pointer to it are two such names.
func (t *translator) checkNodeConversions() {
	if len(t.allMarkedTypes()) == 0 {
		return
	}
	specs := map[types.Object]*ast.TypeSpec{}
	for _, file := range t.files {
		for _, d := range file.Decls {
			if g, ok := d.(*ast.GenDecl); ok {
				for _, s := range g.Specs {
					if s, ok := s.(*ast.TypeSpec); ok {
						specs[t.info.Defs[s.Name]] = s
					}
				}
			}
		}
	}
	const (
		detail = " (also in code that is left out of the model): the pointer has another type with the same fields, so the node has two names, and the model has two values (issue #1730)"
		fix    = "Use one type for the node, or copy it."
	)
	found := map[*types.TypeName]bool{}
	for _, file := range t.files {
		ast.Inspect(file, func(n ast.Node) bool {
			c, ok := n.(*ast.CallExpr)
			if !ok || len(c.Args) != 1 || !t.info.Types[ast.Unparen(c.Fun)].IsType() {
				return true
			}
			for _, tn := range t.madeNodes(t.typeOf(c.Args[0]), t.typeOf(c)) {
				if found[tn] {
					continue
				}
				found[tn] = true // one error for each type
				var at ast.Node = file.Name
				if s := specs[tn]; s != nil {
					at = s
				}
				what := "a conversion of a pointer to a pointer to the //lean:heap type " + tn.Name()
				t.unsupportedFix(at, what, what+", at "+t.filePos(c.Pos())+detail, fix)
			}
			return true
		})
	}
	marked := t.allMarkedTypes()
	for _, pkg := range t.programImports() {
		for _, tn := range marked {
			if !found[tn] && t.depModelOfPkg(pkg).nodeConversions[typeKey(tn)] && t.otherStore(tn.Type().(*types.Named)) {
				found[tn] = true
				what := "a conversion of a pointer to a pointer to the //lean:heap type " + tn.Name()
				t.unsupportedFix(t.files[0].Name, what, what+", in the package "+pkg.Path()+detail, fix)
			}
		}
	}
}

// madeNodes gives the marked types b of a conversion to a *b from a pointer to another type, if
// the pointer can be one to a node of another store. A type parameter has the pointers of its
// constraint, so a conversion to one can have more than one b.
func (t *translator) madeNodes(from, to types.Type) (out []*types.TypeName) {
	for _, b := range pointedTo(to) {
		n := t.nodeType(b)
		if n == nil {
			continue
		}
		for _, a := range pointedTo(from) {
			if types.Identical(a, b) {
				continue
			}
			if t.nodeConversions == nil {
				t.nodeConversions = map[*types.TypeName]bool{}
			}
			t.nodeConversions[n.Origin().Obj()] = true
			if t.otherStore(n) {
				out = append(out, n.Origin().Obj())
			}
		}
	}
	return out
}

// otherStore tells if a place of the state other than a whole node of n can have the fields
// of n: a node of another marked type, or of another instance of n, or a part of a node or of
// a package-level variable.
func (t *translator) otherStore(n *types.Named) bool {
	generic := func(ty types.Type) bool {
		o, ok := types.Unalias(ty).(*types.Named)
		return ok && o.TypeParams().Len() > 0 && o.TypeArgs().Len() == 0 || hasTypeParam(ty, map[types.Type]bool{})
	}
	same := func(ty types.Type) bool {
		if _, ok := ty.Underlying().(*types.Struct); !ok || isTypeParam(ty) {
			return false
		}
		// An instance can have the fields of n if the names are the same.
		return types.IdenticalIgnoreTags(ty.Underlying(), n.Underlying()) ||
			(generic(ty) || generic(n)) && sameNames(ty.Underlying(), n.Underlying())
	}
	part := false
	parts := func(ty types.Type) {
		typesIn(ty, func(ty types.Type) {
			// A pointer to a marked type goes to a whole node.
			part = part || t.nodeType(ty) == nil && same(ty)
		})
	}
	for _, tn := range t.allMarkedTypes() {
		o := tn.Type().(*types.Named)
		switch {
		case o.Obj() != n.Origin().Obj():
			if same(o) {
				return true
			}
		case o.TypeParams().Len() > 0:
			// Two instances differ in a field that has the type parameter.
			for p := range o.TypeParams().TypeParams() {
				if !mentions(o.Underlying(), p) {
					return true
				}
			}
		}
		for i, st := 0, o.Underlying().(*types.Struct); i < st.NumFields(); i++ {
			parts(st.Field(i).Type())
		}
	}
	// A field of a type parameter has the type of an argument. The argument can come from a
	// generic function, so each one of the package counts.
	if slices.ContainsFunc(t.allMarkedTypes(), func(tn *types.TypeName) bool { return tn.Type().(*types.Named).TypeParams().Len() > 0 }) {
		for _, inst := range t.info.Instances {
			for ty := range inst.TypeArgs.Types() {
				parts(ty)
			}
		}
		// The code of a package that this one imports can make the instance. Its types are
		// other objects here, so the names of the fields decide.
		names, _ := fieldNames(n.Underlying())
		for _, pkg := range t.programImports() {
			if t.depModelOfPkg(pkg).argStructs[names] {
				return true
			}
		}
	}
	for _, pkg := range append([]*types.Package{t.pkg}, t.programImports()...) {
		for _, name := range pkg.Scope().Names() {
			if v, ok := pkg.Scope().Lookup(name).(*types.Var); ok {
				parts(v.Type())
			}
		}
	}
	return part
}

// argStructs gives the names of the fields of each struct in a type argument of the package.
func (t *translator) argStructs() map[string]bool {
	out := map[string]bool{}
	for _, inst := range t.info.Instances {
		for ty := range inst.TypeArgs.Types() {
			typesIn(ty, func(ty types.Type) {
				if names, ok := fieldNames(ty.Underlying()); ok && !isTypeParam(ty) {
					out[names] = true
				}
			})
		}
	}
	return out
}

// fieldNames gives the names of the fields of a struct, in order, as one string.
func fieldNames(ty types.Type) (string, bool) {
	st, ok := ty.(*types.Struct)
	if !ok {
		return "", false
	}
	var names []string
	for f := range st.Fields() {
		names = append(names, f.Name())
	}
	return strings.Join(names, ","), true
}

// mentions tells if ty is written with the type parameter p, also as a type argument: then two
// instances with other arguments are other types, also if no field holds a value of type p.
func mentions(ty types.Type, p *types.TypeParam) bool {
	switch u := types.Unalias(ty).(type) {
	case *types.TypeParam:
		return u == p
	case *types.Named:
		for a := range u.TypeArgs().Types() {
			if mentions(a, p) {
				return true
			}
		}
	case *types.Pointer:
		return mentions(u.Elem(), p)
	case *types.Slice:
		return mentions(u.Elem(), p)
	case *types.Array:
		return mentions(u.Elem(), p)
	case *types.Chan:
		return mentions(u.Elem(), p)
	case *types.Map:
		return mentions(u.Key(), p) || mentions(u.Elem(), p)
	case *types.Struct:
		for f := range u.Fields() {
			if mentions(f.Type(), p) {
				return true
			}
		}
	}
	return false // a function or an interface type: not known, so the same
}

// nodeType gives the type if it is a marked type of the program: heapNamed knows only those
// of this package.
func (t *translator) nodeType(ty types.Type) *types.Named {
	if n := heapNamed(ty); n != nil {
		return n
	}
	n, ok := types.Unalias(ty).(*types.Named)
	if !ok || n.Obj().Pkg() == nil || !t.isDep(n.Obj().Pkg()) || !t.depModelOfPkg(n.Obj().Pkg()).marked[n.Obj().Name()] {
		return nil
	}
	return n
}

// allMarkedTypes gives the marked types of the package and of the packages of the program that
// it imports, directly or not.
func (t *translator) allMarkedTypes() []*types.TypeName {
	out := slices.Clone(t.markedTypes())
	for _, pkg := range t.programImports() {
		for _, name := range slices.Sorted(maps.Keys(t.depModelOfPkg(pkg).marked)) {
			if tn, ok := pkg.Scope().Lookup(name).(*types.TypeName); ok {
				out = append(out, tn)
			}
		}
	}
	return out
}

// sameNames tells if two structs have fields with the same names, as an instance of each that
// has the same fields does.
func sameNames(a, b types.Type) bool {
	x, ok1 := a.(*types.Struct)
	y, ok2 := b.(*types.Struct)
	if !ok1 || !ok2 {
		return true // not known
	}
	if x.NumFields() != y.NumFields() {
		return false
	}
	for i := range x.NumFields() {
		if x.Field(i).Name() != y.Field(i).Name() {
			return false
		}
		// A type with no type parameter in it is the same in each instance.
		a, b := x.Field(i).Type(), y.Field(i).Type()
		if seen := map[types.Type]bool{}; !hasTypeParam(a, seen) && !hasTypeParam(b, seen) && !types.IdenticalIgnoreTags(a, b) {
			return false
		}
	}
	return true
}

// pointedTo gives the types that a pointer of type ty can point to.
func pointedTo(ty types.Type) (out []types.Type) {
	if ty == nil {
		return nil
	}
	for _, ty := range termsOf(ty) {
		if p, ok := ty.Underlying().(*types.Pointer); ok {
			out = append(out, p.Elem())
		}
	}
	return out
}
