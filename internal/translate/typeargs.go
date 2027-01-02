package translate

import (
	"go/ast"
	"go/types"
)

// Type arguments whose == is not the equality of the model (issue #1778).
//
// The model of a generic function has DecidableEq for a type parameter with the constraint
// comparable or cmp.Ordered: == never panics, and a == a. That is false in Go for
//   - a float, or a struct or an array with one: NaN != NaN, and NaN has no order;
//   - an interface, or a struct or an array with one: == panics if it has a slice, and it can
//     have a float.
//
// A call with such a type argument is an error, but the function that makes it can be left out
// of the model, and the contract is for each type argument. So the generic function or type is
// the error if code of its package gives it such a type, also through another generic function:
//
//	//lean:ensures r
//	func Refl[T comparable](a T) (r bool) { return a == a }
//
//	func U(x float64) bool { return Refl(x) } // left out
//
// The type argument can be a type parameter of another package, which docs/trust.md is about.

// unequalArg is a type argument whose == is not an equality.
type unequalArg struct {
	ty types.Type
	at ast.Node
}

// unequalArgOf gives a type argument for tp in the code of the package whose == is not an
// equality, or nil.
func (t *translator) unequalArgOf(tp *types.TypeParam) *unequalArg {
	if t.unequalArgs == nil {
		t.unequalArgs = map[*types.TypeParam]*unequalArg{}
		t.findUnequalArgs()
	}
	return t.unequalArgs[tp]
}

func (t *translator) findUnequalArgs() {
	pairs := t.typeArgPairs()
	for changed := true; changed; {
		changed = false
		for _, p := range pairs {
			if t.unequalArgs[p.tp] != nil || p.tp == p.ty {
				continue
			}
			if ty := t.unequal(p.ty, map[types.Type]bool{}); ty != nil {
				t.unequalArgs[p.tp], changed = &unequalArg{ty, p.at}, true
			}
		}
	}
}

// unequal gives the float or the interface in a value of type ty that == compares, or nil. A
// type parameter has the one of its type arguments.
func (t *translator) unequal(ty types.Type, seen map[types.Type]bool) types.Type {
	ty = types.Unalias(ty)
	if seen[ty] {
		return nil
	}
	seen[ty] = true
	if tp, ok := ty.(*types.TypeParam); ok {
		if a := t.unequalArgs[tp]; a != nil {
			return a.ty
		}
		return nil
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		if u.Info()&(types.IsFloat|types.IsComplex) != 0 {
			return ty
		}
	case *types.Interface:
		return ty
	case *types.Array:
		return t.unequal(u.Elem(), seen)
	case *types.Struct:
		for f := range u.Fields() {
			if ty := t.unequal(f.Type(), seen); ty != nil {
				return ty
			}
		}
	}
	return nil
}
