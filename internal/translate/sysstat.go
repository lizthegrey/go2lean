package translate

import (
	"fmt"
	"go/ast"
	"go/types"
)

// os.Stat and os.Lstat in a concurrent program (issue #928).
//
// The model has no disk. Each call gives an error or a file, and a file is a
// directory or not: the model takes each of the three ways (sf.choice), also for two
// calls with one path, since another process can change the disk in between. So a proof
// is true for each state of the disk, and a search can give a false alarm.
//
// An fs.FileInfo is an integer of the model: 0 is nil, 1 is a file and 2 is a
// directory. The call fixes it, as in Go: two calls of IsDir of one value give one
// answer. The error is one that the program did not build, as the text of
// sysunknown.go: it is not nil, and each other comparison has each answer.
//
// The model does not know which file a value is. Go compares two values by their
// pointers, so == of two of them is an error, and so is each method other than IsDir.
// A type of the program that is an fs.FileInfo is an error too (ctxTypes).

const (
	sysFile      = "(.lit 1)"
	sysDirectory = "(.lit 2)"
)

// sysFileInfo says that the type is fs.FileInfo, which os.FileInfo is.
func sysFileInfo(ty types.Type) bool {
	n, ok := types.Unalias(ty).(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "io/fs" && n.Obj().Name() == "FileInfo"
}

// fileInfoInside says that == of two values of the type compares two fs.FileInfo.
func fileInfoInside(ty types.Type) bool {
	if sysFileInfo(ty) {
		return true
	}
	switch u := ty.Underlying().(type) {
	case *types.Struct:
		for f := range u.Fields() {
			if fileInfoInside(f.Type()) {
				return true
			}
		}
	case *types.Array:
		return fileInfoInside(u.Elem())
	}
	return false
}

const fileInfoMsg = "a comparison of two fs.FileInfo (the model does not know which file each one is)"

// statCall gives the call of os.Stat or os.Lstat that the expression is, or nil.
func (t *translator) statCall(e ast.Node) *ast.CallExpr {
	if x, ok := e.(ast.Expr); ok {
		e = ast.Unparen(x)
	}
	c, ok := e.(*ast.CallExpr)
	if !ok || len(c.Args) != 1 {
		return nil
	}
	if fn := t.callee(c); fn == nil || fn.FullName() != "os.Stat" && fn.FullName() != "os.Lstat" {
		return nil
	}
	return c
}

// stat translates info, err = os.Stat(path).
func (sf *sysFunc) stat(lhs []ast.Expr, c *ast.CallExpr, at ast.Node) {
	// The operands of the targets come before the path.
	d, flush := sf.dsts(lhs, at)
	sf.expr(c.Args[0])
	failed, end := sf.newLabel(), sf.newLabel()
	sf.jz(at, sf.choice(at), failed)
	sf.emit(at, fmt.Sprintf(".assign %d (.add %s %s)", d[0], sysFile, sf.choice(at)))
	sf.emit(at, fmt.Sprintf(".assign %d (.lit 0)", d[1]))
	sf.jmp(at, end)
	sf.setLabel(failed)
	sf.emit(at, fmt.Sprintf(".assign %d (.lit 0)", d[0]))
	sf.emit(at, fmt.Sprintf(".assign %d %s", d[1], unknownText))
	sf.setLabel(end)
	flush()
}

// isDirCall gives x of the call x.IsDir() of an fs.FileInfo, or nil.
func (sf *sysFunc) isDirCall(c *ast.CallExpr) ast.Expr {
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != "IsDir" || !sysFileInfo(sf.t.info.TypeOf(sel.X)) {
		return nil
	}
	return sel.X
}

// isDir translates x.IsDir(). A method of a nil interface panics.
func (sf *sysFunc) isDir(x ast.Expr, at ast.Node) string {
	v := sf.tmp()
	sf.emit(at, fmt.Sprintf(".assign %d %s", v, sf.expr(x)))
	sf.check(at, fmt.Sprintf("(.not (.eq (.var %d) (.lit 0)))", v))
	return fmt.Sprintf("(.eq (.var %d) %s)", v, sysDirectory)
}
