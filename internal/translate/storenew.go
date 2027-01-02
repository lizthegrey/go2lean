package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// A pointer that a new struct holds, and a write through it (#1566).
//
//	v := new(T)          v := new(T)
//	v.f = p              *p = x
//	*v.f = x             v.f = p
//
// The two sides do the same in Go. Nothing else has the new struct yet, so nobody can
// see if v.f is set before or after the write, and v.f is p at the write. If p is nil,
// both panic, and v is lost. The model has two copies of the memory of p after
// v.f = p, and the write on the left changes only one of them, so it is an error. On
// the right the copy has the new value.
//
// lowerStoreInNew makes the right side of the left one in the syntax tree, before any
// analysis. It gives a function that takes the change back, or nil if there is none.
// The caller type-checks the files again.
//
// Each new node has a position in the statement whose place it takes, since many
// checks compare positions to see what comes first.
func lowerStoreInNew(info *types.Info, files []*ast.File) (undo func()) {
	var old []func()
	for _, f := range files {
		ast.Inspect(f, func(n ast.Node) bool {
			var list []ast.Stmt
			switch n := n.(type) {
			case *ast.BlockStmt:
				list = n.List
			case *ast.CaseClause:
				list = n.Body
			case *ast.CommClause:
				list = n.Body
			}
			for i := 0; i+2 < len(list); i++ {
				write, store := storeInNew(info, list[i], list[i+1], list[i+2])
				if write == nil {
					continue
				}
				a, b := list[i+1], list[i+2]
				old = append(old, func() { list[i+1], list[i+2] = a, b })
				list[i+1], list[i+2] = write, store
			}
			return true
		})
	}
	if len(old) == 0 {
		return nil
	}
	return func() {
		for _, f := range old {
			f()
		}
	}
}

// storeInNew gives the statements *p = x and v.f = p if the three statements are
// v := new(T) (or v := &T{…}), v.f = p and *v.f = x, where v is a new variable, f a
// field of T itself, and p and x are other variables. Else it gives nil.
func storeInNew(info *types.Info, def, set, write ast.Stmt) (*ast.AssignStmt, *ast.AssignStmt) {
	l, r := oneAssign(def, token.DEFINE)
	id, _ := l.(*ast.Ident)
	if id == nil || info.Defs[id] == nil || !isNewStruct(info, r) {
		return nil, nil
	}
	v := info.Defs[id]
	// field gives the field f of v.f.
	field := func(e ast.Expr) (*ast.SelectorExpr, types.Object) {
		sel, _ := ast.Unparen(e).(*ast.SelectorExpr)
		if sel == nil {
			return nil, nil
		}
		x, _ := sel.X.(*ast.Ident)
		s := info.Selections[sel]
		if x == nil || info.Uses[x] != v || s == nil || s.Kind() != types.FieldVal || len(s.Index()) != 1 {
			return nil, nil
		}
		return sel, s.Obj()
	}
	// other gives a variable that is not v.
	other := func(e ast.Expr) (*ast.Ident, types.Object) {
		x, _ := e.(*ast.Ident)
		if x == nil {
			return nil, nil
		}
		o, _ := info.Uses[x].(*types.Var)
		if o == nil || o == v {
			return nil, nil
		}
		return x, o
	}
	l1, r1 := oneAssign(set, token.ASSIGN)
	l2, r2 := oneAssign(write, token.ASSIGN)
	star, _ := l2.(*ast.StarExpr)
	if l1 == nil || star == nil {
		return nil, nil
	}
	_, f1 := field(l1)
	place, f2 := field(star.X)
	p, po := other(r1)
	x, _ := other(r2)
	if f1 == nil || f1 != f2 || p == nil || x == nil || !types.Identical(po.Type(), f1.Type()) {
		return nil, nil
	}
	at := func(name *ast.Ident, pos token.Pos) *ast.Ident { return &ast.Ident{NamePos: pos, Name: name.Name} }
	return &ast.AssignStmt{Lhs: []ast.Expr{&ast.StarExpr{Star: set.Pos(), X: at(p, set.Pos())}}, TokPos: set.(*ast.AssignStmt).TokPos, Tok: token.ASSIGN, Rhs: []ast.Expr{at(x, p.Pos())}},
		&ast.AssignStmt{Lhs: []ast.Expr{place}, TokPos: write.(*ast.AssignStmt).TokPos, Tok: token.ASSIGN, Rhs: []ast.Expr{at(p, x.Pos())}}
}

// oneAssign gives the two sides of an assignment of one value with the token tok, or
// nil.
func oneAssign(s ast.Stmt, tok token.Token) (l, r ast.Expr) {
	as, ok := s.(*ast.AssignStmt)
	if !ok || as.Tok != tok || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
		return nil, nil
	}
	return as.Lhs[0], as.Rhs[0]
}

// isNewStruct tells if e is new(T) or &T{…} for a struct type T.
func isNewStruct(info *types.Info, e ast.Expr) bool {
	ptr, ok := info.TypeOf(e).(*types.Pointer)
	if !ok {
		return false
	}
	if _, ok := ptr.Elem().Underlying().(*types.Struct); !ok {
		return false
	}
	switch e := e.(type) {
	case *ast.UnaryExpr:
		_, lit := e.X.(*ast.CompositeLit)
		return e.Op == token.AND && lit
	case *ast.CallExpr:
		return isBuiltinCall(info, e, "new")
	}
	return false
}
