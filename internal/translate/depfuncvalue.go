package translate

import (
	"fmt"
	"go/ast"
	"go/types"
)

// A function of another package of the program as a value.
//
//	treemap.NewWith(utils.IntComparator)
//
// is the same program as
//
//	treemap.NewWith(func(x1, x2 interface{}) int { return utils.IntComparator(x1, x2) })
//
// A function value of Go has no address that the program can see, and == of two is not Go, so
// the two cannot be told apart, other than in the text of a stack, and by recover: with
// f := dep.Rec and defer f(), a recover() in Rec stops the panic, and in the literal it is one call
// too deep and gives nil. So this rewrite is right only while a defer of a function value is an
// error (badcmps of TestMultiPkg has the case). rewriteDepFuncs makes this
// rewrite before the analyses, as rewriteSeqRanges does. So there are no rules of its own for such a
// value: the call in the literal has the rules for a call of another package and for code in a
// function literal (a write of an argument, an input, state, a panic, a function that is left out).

// rewriteDepFuncs puts a function literal in the place of each function of another package of
// the program that is a value.
func (t *translator) rewriteDepFuncs() {
	for _, f := range t.files {
		if t.fset.Position(f.Pos()).Filename == builtinsFile {
			continue
		}
		ast.Inspect(f, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.CallExpr:
				t.depFuncValues(n.Args)
			case *ast.ReturnStmt:
				t.depFuncValues(n.Results)
			case *ast.AssignStmt:
				t.depFuncValues(n.Rhs)
			case *ast.ValueSpec:
				t.depFuncValues(n.Values)
			case *ast.CompositeLit:
				t.depFuncValues(n.Elts)
			case *ast.KeyValueExpr:
				n.Value = t.depFuncValue(n.Value)
			}
			return true
		})
	}
}

func (t *translator) depFuncValues(es []ast.Expr) {
	for i, e := range es {
		es[i] = t.depFuncValue(e)
	}
}

// depFuncValue gives the literal for e, if e is pkg.F with a function F of another package of the
// program, and else e. A generic function needs its type arguments, and a variadic one another
// call, so they keep their error.
func (t *translator) depFuncValue(e ast.Expr) ast.Expr {
	sel, ok := ast.Unparen(e).(*ast.SelectorExpr)
	if !ok {
		return e
	}
	fn, ok := t.info.Uses[sel.Sel].(*types.Func)
	if !ok || !t.isDep(fn.Pkg()) {
		return e
	}
	sig := fn.Type().(*types.Signature)
	if sig.Recv() != nil || sig.TypeParams().Len() > 0 || sig.Variadic() {
		return e
	}
	at := sel.Pos()
	call := &ast.CallExpr{Fun: sel, Lparen: at, Rparen: at}
	lit := &ast.FuncLit{
		Type: &ast.FuncType{Func: at, Params: &ast.FieldList{Opening: at, Closing: at}},
		Body: &ast.BlockStmt{Lbrace: at, Rbrace: at},
	}
	scope := types.NewScope(t.pkg.Scope().Innermost(at), at, sel.End(), "function")
	var params, results []*types.Var
	for i := range sig.Params().Len() {
		p := types.NewParam(at, t.pkg, fmt.Sprintf("x%d", i+1), sig.Params().At(i).Type())
		scope.Insert(p)
		params = append(params, p)
		def, use := &ast.Ident{NamePos: at, Name: p.Name()}, &ast.Ident{NamePos: at, Name: p.Name()}
		typ := &ast.Ident{NamePos: at, Name: "_"}
		t.info.Types[typ] = types.TypeAndValue{Type: p.Type()}
		t.info.Defs[def], t.info.Uses[use] = p, p
		t.info.Types[use] = types.TypeAndValue{Type: p.Type()}
		lit.Type.Params.List = append(lit.Type.Params.List, &ast.Field{Names: []*ast.Ident{def}, Type: typ})
		call.Args = append(call.Args, use)
	}
	for r := range sig.Results().Variables() {
		results = append(results, types.NewParam(at, t.pkg, "", r.Type()))
		typ := &ast.Ident{NamePos: at, Name: "_"}
		t.info.Types[typ] = types.TypeAndValue{Type: r.Type()}
		if lit.Type.Results == nil {
			lit.Type.Results = &ast.FieldList{}
		}
		lit.Type.Results.List = append(lit.Type.Results.List, &ast.Field{Type: typ})
	}
	t.info.Scopes[lit.Type] = scope
	t.info.Types[lit] = types.TypeAndValue{Type: types.NewSignatureType(nil, nil, nil, types.NewTuple(params...), types.NewTuple(results...), false)}
	res := types.TypeAndValue{}
	switch sig.Results().Len() {
	case 0:
		lit.Body.List = []ast.Stmt{&ast.ExprStmt{X: call}}
		res.Type = types.NewTuple()
	case 1:
		lit.Body.List = []ast.Stmt{&ast.ReturnStmt{Return: at, Results: []ast.Expr{call}}}
		res.Type = sig.Results().At(0).Type()
	default:
		lit.Body.List = []ast.Stmt{&ast.ReturnStmt{Return: at, Results: []ast.Expr{call}}}
		res.Type = sig.Results()
	}
	t.info.Types[call] = res
	return lit
}
