package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strings"
)

// A map with an any key, map[any]V (issue #340, lean/Go2Lean/AnyMap.lean).
//
// Go compares the dynamic types and the values of two keys, and GoAny does not have all
// that Go compares. So an operation with a key that is not plain (an error, a float, a
// pointer, an array, a slice), and each operation on a map that has such a key, stops with
// GoError.otherKey, which no contract permits. It is a stop as that of a slice expression
// past the length, so the rules of reslice.go hold for it: the code where the model can
// lose the stop is an error.
//
// The key of the model has a type of its own (AnyKey), and each operation is an action of
// GoM. A place of the translator that does not know these maps gives a term with a wrong
// type, which Lean rejects.

// isAnyMap tells if ty is a map with a key of type any.
func (t *translator) isAnyMap(ty types.Type) bool {
	if ty == nil {
		return false
	}
	m, ok := t.substType(ty).Underlying().(*types.Map)
	return ok && isAny(m.Key())
}

// anyMapOp tells if the node n itself is an operation on a map[any]V that can stop.
func (t *translator) anyMapOp(n ast.Node) bool {
	is := func(e ast.Expr) bool { return t.isAnyMap(t.info.Types[e].Type) }
	switch n := n.(type) {
	case *ast.IndexExpr:
		return is(n.X)
	case *ast.CallExpr:
		return t.info.Types[n.Fun].IsBuiltin() && len(n.Args) > 0 && is(n.Args[0]) && !isBuiltinCall(t.info, n, "make")
	case *ast.RangeStmt:
		return is(n.X)
	case *ast.BinaryExpr:
		return (n.Op == token.EQL || n.Op == token.NEQ) && (is(n.X) || is(n.Y))
	case *ast.CompositeLit:
		return is(n) && len(n.Elts) > 0
	}
	return false
}

// hasAnyMapOp tells if n has an operation of anyMapOp in it.
func (t *translator) hasAnyMapOp(n ast.Node) (found bool) {
	ast.Inspect(n, func(n ast.Node) bool {
		found = found || n != nil && t.anyMapOp(n)
		return !found
	})
	return found
}

// anyMapNotHere gives the reason of an operation on a map[any]V that has no translation.
func (t *translator) anyMapNotHere(at ast.Node, what string) string {
	return t.unsupportedFix(at, what+" of a map with an any key",
		what+" of a map with an any key (issue #340): the model has only a literal, m[k], v, ok := m[k], m[k] = v, delete, len, a comparison with nil and range",
		"Use a map with a key of one type, or do this in a function with //lean:trusted")
}

// anyMapKey gives the key k of an operation on the map[any]V mt as an any.
func (f *funcCtx) anyMapKey(k ast.Expr, mt *types.Map) string {
	return atom(strip(f.valueAs(k, mt.Key())))
}

// anyMapFind gives m[k] for a map[any]V, as an action: fn is find, or find? for v, ok.
func (f *funcCtx) anyMapFind(e *ast.IndexExpr, fn string) string {
	mt := f.t.typeOf(e.X).Underlying().(*types.Map)
	if f.pure {
		return f.t.anyMapNotHere(e, "a read in a loop condition")
	}
	if !f.t.defaultIsZero(mt.Elem()) {
		return f.t.anyMapNotHere(e, "a read with values of this type")
	}
	return fmt.Sprintf("%s.%s %s", atom(f.value(e.X)), fn, f.anyMapKey(e.Index, mt))
}

// anyMapLit gives a literal of the map[any]V ty.
func (f *funcCtx) anyMapLit(e *ast.CompositeLit, ty types.Type) string {
	mt := ty.Underlying().(*types.Map)
	var pairs []string
	for _, el := range e.Elts {
		kv := el.(*ast.KeyValueExpr)
		pairs = append(pairs, "("+strip(f.valueAs(kv.Key, mt.Key()))+", "+strip(f.valueAs(kv.Value, mt.Elem()))+")")
	}
	if len(pairs) == 0 {
		return "(AnyMap.make : " + f.t.leanType(ty, e) + ")"
	}
	if f.pure || f.fd == nil {
		return f.t.anyMapNotHere(e, "a literal with entries, in the first value of a package-level variable or in a loop condition,")
	}
	return fmt.Sprintf("(← (AnyMap.ofList [%s] : GoM %s))", strings.Join(pairs, ", "), f.t.leanType(ty, e))
}

// inAnyMapEntry tells if the place e is a part of an entry of a map[any]V: m[k][i], but not m[k].
func (t *translator) inAnyMapEntry(e ast.Expr) bool {
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.SelectorExpr:
			e = x.X
		case *ast.IndexExpr:
			e = x.X
		case *ast.SliceExpr:
			e = x.X
		case *ast.StarExpr:
			e = x.X
		default:
			return false
		}
		if ix, ok := ast.Unparen(e).(*ast.IndexExpr); ok && t.isAnyMap(t.info.Types[ix.X].Type) {
			return true
		}
	}
}

// anyMapUsers gives the declarations of the package that can reach an operation on a
// map[any]V.
func (t *translator) anyMapUsers() map[types.Object]bool {
	return t.taintFrom(t.hasAnyMapOp, func(u types.Object) bool {
		m := t.capDepModel(u)
		return m != nil && m.anyMaps[funcKey(u.(*types.Func))]
	})
}

// checkFirstAnyMaps rejects the init functions and the first values of package-level
// variables that reach an operation on a map[any]V. The model runs them with GoM.valueD,
// which gives a default for a stop, and Go goes on with the map that it has.
func (t *translator) checkFirstAnyMaps() {
	ops := t.anyMapUsers()
	for _, d := range t.scope.decls {
		_, isFunc := d.node.(*ast.FuncDecl)
		if isFunc && !isInit(d) || !ops[d.obj] && !(isInit(d) && t.hasAnyMapOp(d.node)) {
			continue
		}
		what := "the first value of " + d.obj.Name()
		if isFunc {
			what = "an init function"
		}
		t.unsupportedFix(d.node, "an operation on a map with an any key in an init function or a first value",
			what+" reaches an operation on a map with an any key (issue #340): the model does not know the result for each key, and no proof shows there that the keys are plain",
			"Fill the map in a function that the program calls later")
	}
}
