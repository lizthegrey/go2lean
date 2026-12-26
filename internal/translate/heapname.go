package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// The path of an alias through the nodes of the heap (alias.go). q := &p.next.n is
// p.next.n only while p.next is the same node. Another pointer to the node of p can
// write p.next, also in a called function. So the root of the place and its steps
// do not tell which write changes the path, and the check compares fields.

// pathFields gives the fields of nodes that the place of the alias a depends on: for
// &p.next.n the field next, and for &p.xs[i] the field xs.
func (t *translator) pathFields(a *alias) []nodeField {
	if a.kind == aliasPtr {
		return t.nodeFieldsIn(a.place)
	}
	for e := ast.Unparen(a.place); ; {
		switch x := e.(type) {
		case *ast.SelectorExpr:
			if ty := t.typeOf(x.X); ty != nil {
				if _, ok := ty.Underlying().(*types.Pointer); ok {
					return t.nodeFieldsIn(x.X)
				}
			}
			e = ast.Unparen(x.X)
		case *ast.StarExpr:
			return t.nodeFieldsIn(x.X)
		case *ast.IndexExpr:
			return t.nodeFieldsIn(x.X)
		case *ast.SliceExpr:
			return t.nodeFieldsIn(x.X)
		default:
			return nil
		}
	}
}

// nodeField is a field of a //lean:heap type, or "*" for the whole node.
type nodeField struct {
	of   *types.TypeName
	name string
}

// nodeFieldsIn gives the fields of nodes that n names.
func (t *translator) nodeFieldsIn(n ast.Node) []nodeField {
	var out []nodeField
	ast.Inspect(n, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.SelectorExpr:
			if tn := heapPtrElem(t.typeOf(x.X)); tn != nil {
				out = append(out, nodeField{tn.Obj(), x.Sel.Name})
			}
		case *ast.StarExpr:
			if tn := heapPtrElem(t.typeOf(x.X)); tn != nil {
				out = append(out, nodeField{tn.Obj(), "*"})
			}
		}
		return true
	})
	return out
}

// writesPath tells if the write of the place l can change one of the fields. A write
// of an element that holds no memory and no node leaves the slice where it is: it
// counts only with elems.
func (t *translator) writesPath(l ast.Expr, fields []nodeField, elems bool) bool {
	l = ast.Unparen(l)
	if x, ok := l.(*ast.IndexExpr); ok && !elems {
		if ty := t.typeOf(x); ty != nil && !mayShare(ty) && len(heapReach(ty, map[types.Type]bool{})) == 0 {
			return false
		}
	}
	tn, name := t.heapWriteTarget(l)
	for _, f := range fields {
		if tn == f.of && (name == f.name || name == "*" || f.name == "*") {
			return true
		}
	}
	return false
}

// callWritesPath tells if a call of fn can change one of the fields. It runs before
// findHeapEffects, so it looks at the code of fn and of the functions that fn names.
func (t *translator) callWritesPath(fn *types.Func, fields []nodeField, elems bool) bool {
	if len(fields) == 0 {
		return false
	}
	for _, f := range fields {
		if f.of.Pkg() != t.pkg {
			return true // the code of the other package is not here
		}
	}
	seen := map[*types.Func]bool{}
	var visit func(fn *types.Func) bool
	visit = func(fn *types.Func) bool {
		fd := t.declOf(fn)
		if seen[fn] || fd == nil || fd.Body == nil {
			return false
		}
		seen[fn] = true
		if docHas(fd.Doc, "//lean:trusted") {
			// It can give a node to the library.
			for _, p := range allParams(fn.Type().(*types.Signature)) {
				for _, tn := range heapReach(p.Type(), map[types.Type]bool{}) {
					for _, f := range fields {
						if f.of == tn {
							return true
						}
					}
				}
			}
		}
		found := false
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			var ls []ast.Expr
			switch n := n.(type) {
			case *ast.CallExpr:
				// delete(p.m, k), clear(p.m) and copy(p.a[:], v).
				if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok && len(n.Args) > 0 {
					if b, ok := t.info.Uses[id].(*types.Builtin); ok {
						switch b.Name() {
						case "delete", "clear", "copy":
							ls = n.Args[:1]
						}
					}
				}
			case *ast.AssignStmt:
				ls = n.Lhs
			case *ast.IncDecStmt:
				ls = []ast.Expr{n.X}
			case *ast.RangeStmt:
				ls = []ast.Expr{n.Key, n.Value}
			case *ast.UnaryExpr:
				if n.Op == token.AND {
					ls = []ast.Expr{n.X}
				}
			case *ast.SelectorExpr:
				// p.c.set() with a pointer receiver writes p.c.
				if s := t.info.Selections[n]; s != nil && s.Kind() == types.MethodVal {
					ls = []ast.Expr{n.X}
				}
			case *ast.Ident:
				if f, ok := t.info.Uses[n].(*types.Func); ok && f.Pkg() == t.pkg {
					found = found || visit(f.Origin())
				}
			}
			for _, l := range ls {
				found = found || l != nil && t.writesPath(l, fields, elems)
			}
			return !found
		})
		return found
	}
	return visit(fn.Origin())
}
