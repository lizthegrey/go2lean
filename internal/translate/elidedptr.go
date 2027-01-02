package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// writeElided writes the & and the type that a literal of pointers can leave out, before the
// other checks: []*T{{k: 1}} is []*T{&T{k: 1}} (gofmt -s makes the first form). So each rule
// for &T{…} applies to it: new memory, a node of the heap, and a second name.
func (t *translator) writeElided() {
	// The type of a literal is a pointer only if the literal leaves it out.
	elided := func(e ast.Expr) ast.Expr {
		lit, ok := e.(*ast.CompositeLit)
		if !ok {
			return e
		}
		tv, ok := t.info.Types[lit]
		if !ok {
			return e
		}
		p, ok := types.Unalias(tv.Type).Underlying().(*types.Pointer)
		if !ok {
			return e
		}
		u := &ast.UnaryExpr{OpPos: lit.Pos(), Op: token.AND, X: lit}
		t.info.Types[u] = tv
		tv.Type = p.Elem()
		t.info.Types[lit] = tv
		return u
	}
	for _, f := range t.files {
		ast.Inspect(f, func(n ast.Node) bool {
			lit, ok := n.(*ast.CompositeLit)
			if !ok {
				return true
			}
			for i, el := range lit.Elts {
				if kv, ok := el.(*ast.KeyValueExpr); ok {
					kv.Key, kv.Value = elided(kv.Key), elided(kv.Value)
				} else {
					lit.Elts[i] = elided(el)
				}
			}
			return true
		})
	}
}
