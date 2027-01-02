package translate

import (
	"go/ast"
	"go/types"
)

// Nodes of another package (issue #1785).
//
// The model has the nodes of a //lean:heap type in the state of the package that declares it.
// The importer does not know that store: a *dep.N would be a pointer with one owner, whose
// value it has itself, and a write of the node in dep would not be in the model. So a function
// and a declaration of the importer cannot have a value with such a node in it. A struct of dep
// with a field *N can go through the importer: only dep reads the node.

// depNode gives the marked type of another package whose nodes a value of type ty gives the
// importer, or nil.
func (t *translator) depNode(ty types.Type) *types.Named {
	seen := map[types.Type]bool{}
	var walk func(ty types.Type) *types.Named
	tuple := func(l *types.Tuple) *types.Named {
		for v := range l.Variables() {
			if n := walk(v.Type()); n != nil {
				return n
			}
		}
		return nil
	}
	walk = func(ty types.Type) *types.Named {
		if ty == nil || seen[ty] {
			return nil
		}
		seen[ty] = true
		if n, ok := types.Unalias(ty).(*types.Named); ok {
			if m := t.nodeType(n); m != nil && m.Obj().Pkg() != t.pkg {
				return m
			}
			for a := range n.TypeArgs().Types() {
				if m := walk(a); m != nil {
					return m
				}
			}
			if _, isStruct := n.Underlying().(*types.Struct); isStruct && n.Obj().Pkg() != t.pkg {
				return nil
			}
		}
		if isTypeParam(ty) {
			return nil
		}
		switch u := ty.Underlying().(type) {
		case *types.Pointer:
			return walk(u.Elem())
		case *types.Slice:
			return walk(u.Elem())
		case *types.Array:
			return walk(u.Elem())
		case *types.Chan:
			return walk(u.Elem())
		case *types.Map:
			if n := walk(u.Key()); n != nil {
				return n
			}
			return walk(u.Elem())
		case *types.Tuple:
			return tuple(u)
		case *types.Signature:
			if n := tuple(u.Params()); n != nil {
				return n
			}
			return tuple(u.Results())
		case *types.Struct:
			for f := range u.Fields() {
				if n := walk(f.Type()); n != nil {
					return n
				}
			}
		}
		return nil
	}
	return walk(ty)
}

// rejectDepNode records the error for a value of the type n of another package at a node.
func (t *translator) rejectDepNode(at ast.Node, n *types.Named) string {
	if at == nil { // a caller of leanType that only wants the text
		at = t.cur
	}
	name := n.Obj().Pkg().Name() + "." + n.Obj().Name()
	return t.unsupportedFix(at, "a node of a //lean:heap type of another package",
		"a node of the //lean:heap type "+name+" of another package: the nodes are in the state of that package, and the model of this one does not see its writes (issue #1785)"+t.copies.reason(n.Obj().Pkg()),
		"Put the code that reads or writes the node in the package of the type, and call it with values that are not nodes.")
}

// checkDepNodes rejects the function fd if its body has a value with a node of another package
// in it. The types of its parameters and results are checked in leanType.
func (t *translator) checkDepNodes(fd *ast.FuncDecl) {
	if fd.Body == nil || docHas(fd.Doc, "//lean:trusted") {
		return
	}
	if e, n := t.exprNode(fd.Body, t.info); n != nil {
		t.rejectDepNode(e, n)
	}
}

// exprNode gives the first expression in root whose value has a node of another package in it, and
// the type of the node. A promoted field or method has its path here (e.Node.V for e.V: embed.go).
func (t *translator) exprNode(root ast.Node, info *types.Info) (at ast.Expr, n *types.Named) {
	ast.Inspect(root, func(m ast.Node) bool {
		e, ok := m.(ast.Expr)
		if !ok || n != nil {
			return n == nil
		}
		if n = t.depNode(info.TypeOf(e)); n != nil {
			at = e
		}
		return n == nil
	})
	return at, n
}
