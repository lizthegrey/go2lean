package translate

import (
	"fmt"
	"go/ast"
	"go/types"
	"strings"
)

// A struct T with a field of type []T or []*T contains itself through a slice. Lean cannot
// define a structure with a field Slice T in T: a Slice has a proof of its size, and Lean
// permits no proof about the type that it is defining. It can with an Array. So the structure
// has the field kids'raw with the array, and the function T.kids gives the Slice. A Go name has
// no prime, so no field of the program has such a name.
//
// A read x.kids is the same in the model for both. Each write of the field (a literal, an
// assignment) gives the array of a Slice (fieldInit), so T.kids gives that Slice back. If a
// write were to miss this, the Lean code would not build, as T has no field kids.

// selfSliceForm tells if ty is []T or []*T for the struct T, and if it is *[]T or *[]*T. The
// slice can have a name (type edges []edge).
func selfSliceForm(ty types.Type) (elem *types.Named, ptr bool) {
	ty = types.Unalias(ty)
	if p, ok := ty.(*types.Pointer); ok {
		ty, ptr = types.Unalias(p.Elem()), true
	}
	s, ok := ty.Underlying().(*types.Slice)
	if !ok {
		return nil, false
	}
	e := types.Unalias(s.Elem())
	if p, ok := e.(*types.Pointer); ok {
		e = types.Unalias(p.Elem())
	}
	n, ok := e.(*types.Named)
	if !ok || heapNamed(n) != nil {
		return nil, false
	}
	if _, ok := n.Underlying().(*types.Struct); !ok {
		return nil, false
	}
	return n, ptr
}

// rawField tells if the model of the struct type owner, or of the struct that it points to, has
// the array of its field name, and not the Slice. ptr tells if the field is a pointer to a slice.
func rawField(owner types.Type, name string) (raw, ptr bool) {
	if owner == nil {
		return false, false // the name of a package
	}
	owner = types.Unalias(owner)
	if p, ok := owner.Underlying().(*types.Pointer); ok {
		owner = types.Unalias(p.Elem())
	}
	n, ok := owner.(*types.Named)
	if !ok {
		return false, false
	}
	st, ok := n.Underlying().(*types.Struct)
	if !ok {
		return false, false
	}
	for f := range st.Fields() {
		if f.Name() == name {
			e, ptr := selfSliceForm(f.Type())
			return e != nil && sameInstance(e, n), ptr
		}
	}
	return false, false
}

// sameInstance tells if e, the type in a field of n, is n. The declaration of a generic type has
// no type arguments, and *T[K] in it has its type parameters.
func sameInstance(e, n *types.Named) bool {
	if n.TypeArgs().Len() > 0 || n.TypeParams().Len() == 0 {
		return types.Identical(e, n)
	}
	if e.Obj() != n.Obj() {
		return false
	}
	for i := range e.TypeArgs().Len() {
		if !types.Identical(e.TypeArgs().At(i), n.TypeParams().At(i)) {
			return false
		}
	}
	return true
}

// rawFields are the fields of the struct type owner for which rawField is true.
func rawFields(owner types.Type) []*types.Var {
	var out []*types.Var
	if st, ok := owner.Underlying().(*types.Struct); ok {
		for f := range st.Fields() {
			if raw, _ := rawField(owner, f.Name()); raw {
				out = append(out, f)
			}
		}
	}
	return out
}

// fieldInit gives the Lean text that sets the field name of a struct of type owner to value, in
// a structure instance: `k := 1`.
func (t *translator) fieldInit(owner types.Type, name, value string, at ast.Node) string {
	if owner == nil {
		return leanField(name) + " := " + value // the name of a package: an error
	}
	raw, ptr := rawField(owner, name)
	if !raw {
		return modelField(owner, name) + " := " + value
	}
	owner = types.Unalias(owner)
	if p, ok := owner.Underlying().(*types.Pointer); ok {
		owner = p.Elem()
	}
	var ty types.Type
	for f := range owner.Underlying().(*types.Struct).Fields() {
		if f.Name() == name {
			ty = f.Type()
		}
	}
	data := "Slice.data"
	if ptr {
		data = "Option.map Slice.data"
	}
	return fmt.Sprintf("%s := %s (%s : %s)", rawName(name), data, value, t.rawFieldType(ty, "Slice", at))
}

// rawName is the name of the field with the array.
func rawName(name string) string { return name + "'raw" }

// rawFieldType gives the Lean type of a field of rawFields, with of for the slice: Slice for
// its value, and Array for the field of the structure. It does not use the name of the slice
// type, as its declaration is after the one of the struct.
func (t *translator) rawFieldType(ty types.Type, of string, at ast.Node) string {
	ty = types.Unalias(ty)
	p, ptr := ty.(*types.Pointer)
	if ptr {
		ty = types.Unalias(p.Elem())
	}
	out := of + " " + atom(t.leanType(ty.Underlying().(*types.Slice).Elem(), at))
	if ptr {
		return "Option (" + out + ")"
	}
	return out
}

// rawFieldDecl gives the line of the structure for a field of rawFields. The name of the array is
// from the root, as the struct or a type parameter can have the name Array (issue #1955).
func (t *translator) rawFieldDecl(f *types.Var, at ast.Node) string {
	zero := "#[]"
	if _, ok := types.Unalias(f.Type()).(*types.Pointer); ok {
		zero = "none"
	}
	return fmt.Sprintf("  %s : %s := %s\n", rawName(f.Name()), t.rawFieldType(f.Type(), "_root_.Array", at), zero)
}

// rawFieldFuncs gives the functions T.kids for the fields of rawFields. tparams are the binders
// of a generic type.
func (t *translator) rawFieldFuncs(obj *types.TypeName, tparams string, at ast.Node) string {
	var b strings.Builder
	for _, f := range rawFields(obj.Type()) {
		_, ptr := rawField(obj.Type(), f.Name())
		n, self, binders := leanName(obj.Name()), leanName(obj.Name()), ""
		if tparams != "" {
			var names []string
			for p := range obj.Type().(*types.Named).TypeParams().TypeParams() {
				names = append(names, typeParamName(p))
			}
			of := strings.Join(names, " ")
			self += " " + of
			binders = strings.TrimRight(strings.Replace(tparams, "("+of+" : Type)", "{"+of+" : Type}", 1), " ")
		}
		of := "Slice.ofArray"
		if ptr {
			of = "Option.map Slice.ofArray"
		}
		fmt.Fprintf(&b, "\n/-- The field `%s` of `%s`. The structure has its array, as Lean permits no `Slice` of a type in the type itself. -/\n", f.Name(), obj.Name())
		fmt.Fprintf(&b, "@[simp, go_simp] def %s.%s%s (x' : %s) : %s := %s x'.%s\n", n, leanField(f.Name()), binders, self, t.rawFieldType(f.Type(), "Slice", at), of, rawName(f.Name()))
	}
	return b.String()
}

// selfElem tells if ty is a slice of a struct, or of pointers to it, whose own fields make the
// slice contain itself: those fields have the array, or the model leaves them out. So Lean can
// define the type of the slice. It cannot if the slice is in a type argument of the struct:
// kids []P[G] in G.
func (t *translator) selfElem(ty types.Type) bool {
	if _, ok := ty.(*types.Slice); !ok {
		return false
	}
	e, _ := selfSliceForm(ty)
	if e == nil {
		return false
	}
	for a := range e.TypeArgs().Types() {
		if reachesType(a, ty, map[types.Type]bool{}) {
			return false
		}
	}
	return true
}
