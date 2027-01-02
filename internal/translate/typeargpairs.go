package translate

import (
	"go/ast"
	"go/types"
	"strconv"
)

// typeArgPair is a type argument ty for the type parameter tp, at a place in the code. key
// names tp in its package (typeParamKey).
type typeArgPair struct {
	tp  *types.TypeParam
	key string
	ty  types.Type
	at  ast.Node
}

// typeParamKey names the type parameter i of a function (funcKey) or a type of a package.
func typeParamKey(owner string, i int) string { return owner + "#" + strconv.Itoa(i) }

// typeArgPairs gives the type arguments in the code of the package, also in code that is left
// out of the model: of the functions, and of the types, also where no name in the code has
// the instance, as for the result of newSet[float64](). Each type parameter of a receiver has the
// one of its type as its type argument.
func (t *translator) typeArgPairs() []typeArgPair {
	var pairs []typeArgPair
	add := func(tps *types.TypeParamList, args *types.TypeList, owner string, at ast.Node) {
		for i := range min(tps.Len(), args.Len()) {
			pairs = append(pairs, typeArgPair{tps.At(i), typeParamKey(owner, i), args.At(i), at})
		}
	}
	seen, met := map[types.Type]bool{}, map[types.Type]bool{}
	typesOf := func(ty types.Type, at ast.Node) {
		if met[ty] {
			return
		}
		met[ty] = true
		typesIn(ty, func(ty types.Type) {
			if n, ok := types.Unalias(ty).(*types.Named); ok && n.TypeArgs().Len() > 0 && !seen[n] {
				seen[n] = true
				add(n.Origin().TypeParams(), n.TypeArgs(), n.Obj().Name(), at)
			}
		})
	}
	for _, f := range t.files {
		ast.Inspect(f, func(n ast.Node) bool {
			if e, ok := n.(ast.Expr); ok {
				if ty := t.info.Types[e].Type; ty != nil {
					typesOf(ty, e)
				}
			}
			id, ok := n.(*ast.Ident)
			if !ok {
				return true
			}
			obj := t.info.Uses[id]
			if obj == nil {
				obj = t.info.Defs[id]
			}
			if obj != nil && obj.Type() != nil {
				typesOf(obj.Type(), id)
			}
			if fn, ok := obj.(*types.Func); ok {
				sig := fn.Origin().Type().(*types.Signature)
				add(sig.TypeParams(), t.info.Instances[id].TypeArgs, funcKey(fn), id)
			}
			return true
		})
	}
	// The type parameter of a method is not the one of its type: K in func (b Box[K]).
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		sig := fn.Type().(*types.Signature)
		if n := recvNamed(sig); n != nil {
			for i := range sig.RecvTypeParams().Len() {
				pairs = append(pairs, typeArgPair{sig.RecvTypeParams().At(i), "", n.Origin().TypeParams().At(i), fd.Name})
			}
		}
	})
	return pairs
}
