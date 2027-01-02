package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// A runtime.Func is a handle into the runtime, not an owned Go struct.
// In particular, inlined functions can get fresh addresses on each lookup.
// Permit only nil tests and direct observations of a lookup or a fresh local.
func (f *funcCtx) runtimeFuncRead(e ast.Expr) bool {
	switch p := f.parentOf(e).(type) {
	case *ast.BinaryExpr:
		return (p.Op == token.EQL || p.Op == token.NEQ) &&
			(isNil(f.t.info, p.X) || isNil(f.t.info, p.Y))
	case *ast.SelectorExpr:
		c, ok := f.parentOf(p).(*ast.CallExpr)
		return ok && ast.Unparen(c.Fun) == p && ast.Unparen(p.X) == e &&
			(p.Sel.Name == "Name" || p.Sel.Name == "FileLine")
	}
	return false
}

func (f *funcCtx) runtimeFuncLocal(c *ast.CallExpr) types.Object {
	s, ok := f.parentOf(c).(*ast.AssignStmt)
	if !ok || s.Tok != token.DEFINE || len(s.Lhs) != 1 || ast.Unparen(s.Rhs[0]) != c {
		return nil
	}
	id, ok := s.Lhs[0].(*ast.Ident)
	if !ok {
		return nil
	}
	obj := f.t.info.Defs[id]
	for _, use := range f.facts().uses[obj] {
		if f.facts().inLit[use] || !f.runtimeFuncRead(use) {
			return nil
		}
	}
	return obj
}

func (f *funcCtx) runtimeFuncObject(obj types.Object) bool {
	path, name, ptr := sysNamed(obj.Type())
	if path != "runtime" || name != "Func" || !ptr || f.fd == nil {
		return false
	}
	src := f.facts().sources[obj]
	if len(src) != 1 {
		return false
	}
	c, ok := ast.Unparen(src[0]).(*ast.CallExpr)
	return ok && isPkgFunc(f.t.info, c, "runtime", "FuncForPC") && f.runtimeFuncLocal(c) == obj
}

func (f *funcCtx) runtimeFuncReceiver(e ast.Expr) bool {
	switch x := ast.Unparen(e).(type) {
	case *ast.CallExpr:
		return isPkgFunc(f.t.info, x, "runtime", "FuncForPC")
	case *ast.Ident:
		obj := f.t.info.Uses[x]
		return obj != nil && f.runtimeFuncObject(obj)
	}
	return false
}
