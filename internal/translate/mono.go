package translate

import (
	"fmt"
	"go/ast"
	"go/types"
	"strings"
)

// A generic function whose type parameters have constraints that are
// unions of exact types, such as [T string | []byte], is translated once for
// each combination of the types (an instance). The instance for string is
// F_string, and for []byte F_slice_byte. A call uses the instance of its
// type arguments.
//
// A generic struct has one Lean structure, also when its constraint is a union
// of integer types ([GoInteger T]). Then its methods, and each function with
// such a struct of its own type parameter in the signature, are translated
// once for all the types: arithmetic and an order of values of T are errors in
// them, as Go2Lean has no laws of an integer type that it does not know.

// monoInst is one instance: the type of each type parameter.
type monoInst struct {
	subst  map[*types.TypeParam]types.Type
	suffix string
}

// unionTerms gives the types of a constraint that is a union of exact
// types, or nil.
func unionTerms(tp *types.TypeParam) []types.Type {
	iface, ok := tp.Constraint().Underlying().(*types.Interface)
	if !ok || iface.NumMethods() != 0 || iface.NumEmbeddeds() != 1 {
		return nil
	}
	u, ok := iface.EmbeddedType(0).(*types.Union)
	if !ok {
		return nil
	}
	var out []types.Type
	for i := 0; i < u.Len(); i++ {
		if u.Term(i).Tilde() {
			return nil
		}
		out = append(out, u.Term(i).Type())
	}
	return out
}

// isIntegerUnion tells if the constraint of tp is a union of integer types.
func isIntegerUnion(tp *types.TypeParam) bool {
	terms := unionTerms(tp)
	for _, ty := range terms {
		if !isInteger(ty) {
			return false
		}
	}
	return len(terms) > 0
}

// isIntegerParam tells if ty is a type parameter with a union of integer types.
func isIntegerParam(ty types.Type) bool {
	tp, ok := types.Unalias(ty).(*types.TypeParam)
	return ok && isIntegerUnion(tp)
}

// hasUnionStruct tells if ty has in it an instance of a generic type whose
// constraint is a union, with a type parameter as the argument.
func hasUnionStruct(ty types.Type) bool {
	switch ty := types.Unalias(ty).(type) {
	case *types.Named:
		for i := range ty.TypeArgs().Len() {
			arg := ty.TypeArgs().At(i)
			if _, ok := types.Unalias(arg).(*types.TypeParam); ok && unionTerms(ty.TypeParams().At(i)) != nil || hasUnionStruct(arg) {
				return true
			}
		}
	case *types.Pointer:
		return hasUnionStruct(ty.Elem())
	case *types.Slice:
		return hasUnionStruct(ty.Elem())
	case *types.Array:
		return hasUnionStruct(ty.Elem())
	case *types.Map:
		return hasUnionStruct(ty.Key()) || hasUnionStruct(ty.Elem())
	case *types.Signature:
		return hasUnionStruct(ty.Params()) || hasUnionStruct(ty.Results())
	case *types.Tuple:
		for i := range ty.Len() {
			if hasUnionStruct(ty.At(i).Type()) {
				return true
			}
		}
	}
	return false
}

// monoInstances gives the instances of a generic function whose type
// parameters all have union constraints, or nil. A function with a generic
// struct of its type parameter in the signature has none (see above).
func (t *translator) monoInstances(fn *types.Func) []monoInst {
	sig := fn.Type().(*types.Signature)
	tps := sig.TypeParams()
	if tps == nil || tps.Len() == 0 || sig.Recv() != nil || hasUnionStruct(sig) {
		return nil
	}
	insts := []monoInst{{subst: map[*types.TypeParam]types.Type{}}}
	for i := 0; i < tps.Len(); i++ {
		terms := unionTerms(tps.At(i))
		if terms == nil {
			return nil
		}
		var next []monoInst
		for _, in := range insts {
			for _, ty := range terms {
				s := map[*types.TypeParam]types.Type{}
				for k, v := range in.subst {
					s[k] = v
				}
				s[tps.At(i)] = ty
				next = append(next, monoInst{subst: s, suffix: joinSuffix(in.suffix, typeSuffix(ty))})
			}
		}
		insts = next
	}
	return insts
}

// typeBinders gives the Lean binders of the type parameters of a function or
// of its receiver, with their instances, and the names of the parameters ("_"
// for an instance).
func (t *translator) typeBinders(sig *types.Signature, at ast.Node) (binders, names []string) {
	tps := sig.TypeParams()
	if sig.RecvTypeParams().Len() > 0 {
		tps = sig.RecvTypeParams()
	}
	if tps.Len() == 0 {
		return nil, nil
	}
	var insts []string
	for i := range tps.Len() {
		names = append(names, typeParamName(tps.At(i)))
		insts = append(insts, t.constraintInstances(tps.At(i), at)...)
	}
	binders = append([]string{"{" + strings.Join(names, " ") + " : Type}"}, insts...)
	for range insts {
		names = append(names, "_")
	}
	return binders, names
}

// typeParamName gives the Lean name of a type parameter. One with the name _
// (`func (m M[_, V]) Len() int`) has a name that no Go name has, as Lean would
// read the _ as a type to find.
func typeParamName(tp *types.TypeParam) string {
	if name := tp.Obj().Name(); name != "_" {
		return leanName(name)
	}
	return fmt.Sprintf("T%d'", tp.Index())
}

func joinSuffix(a, b string) string {
	if a == "" {
		return b
	}
	return a + "_" + b
}

// typeSuffix gives a name part for a type: string, slice_byte.
func typeSuffix(ty types.Type) string {
	s := types.TypeString(ty, func(*types.Package) string { return "" })
	r := strings.NewReplacer("[]", "slice_", "*", "ptr_", "[", "_", "]", "_", " ", "_", ".", "_")
	return strings.Trim(r.Replace(s), "_")
}

// substType gives a type with the type parameters of the instance that is
// translated now.
func (t *translator) substType(ty types.Type) types.Type {
	if tp, ok := ty.(*types.TypeParam); ok {
		if s, ok := t.typeSubst[tp]; ok {
			return s
		}
	}
	return ty
}

// calledIdent gives the name of a function: F, or F in pkg.F.
func calledIdent(x ast.Expr) *ast.Ident {
	if sel, ok := x.(*ast.SelectorExpr); ok {
		return sel.Sel
	}
	id, _ := x.(*ast.Ident)
	return id
}

// callInstance gives the name suffix of the instance that a call of a
// generic function with union constraints uses, or "".
func (t *translator) callInstance(c *ast.CallExpr, fn *types.Func) string {
	if t.monoInstances(fn) == nil {
		return ""
	}
	var id *ast.Ident
	switch x := ast.Unparen(c.Fun).(type) {
	case *ast.Ident, *ast.SelectorExpr:
		id = calledIdent(x)
	case *ast.IndexExpr:
		id = calledIdent(x.X)
	case *ast.IndexListExpr:
		id = calledIdent(x.X)
	}
	if id == nil {
		return ""
	}
	inst, ok := t.info.Instances[id]
	if !ok {
		return ""
	}
	suffix := ""
	for i := 0; i < inst.TypeArgs.Len(); i++ {
		arg := t.substType(inst.TypeArgs.At(i))
		if isTypeParam(arg) {
			t.unsupported(c, "a call of "+fn.Name()+", which is translated once for each type, with the type parameter "+types.TypeString(arg, t.qualifier)+" of code that is translated once for all of them")
		}
		suffix = joinSuffix(suffix, typeSuffix(arg))
	}
	return suffix
}
