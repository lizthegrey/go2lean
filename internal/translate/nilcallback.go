package translate

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"
)

// A call with nil for a callback (issue #1935).
//
//	func New(size int) *Cache { return NewWithEvict(size, nil) }
//
//	func NewWithEvict(size int, f func(k int)) *Cache {
//		c := &Cache{f: f}
//		if f != nil {
//			f = c.onEvicted // a method value with a pointer receiver: an error
//		}
//		…
//	}
//
// The model has no form for the method value, and for the call with nil the code never makes it. So
// expandNilCalls gives the package a second function for such a call, with no parameter f and without
// the branch:
//
//	func New(size int) *Cache { return NewWithEvictNil(size) }
//
//	func NewWithEvictNil(size int) *Cache { var f func(k int); c := &Cache{f: f}; … }
//
// This is the same Go program if f is nil at each `if f != nil`. It is, if the code assigns f only in
// these branches. The new package is type-checked, and stays as it was if that fails. NewWithEvict
// stays too, for the other calls and for each analysis of the code that is left out of the model.
//
// Only a callee that assigns f a method value with a pointer receiver in such a branch has a copy:
// that is an error without this, so no other model changes.

// nilCallee is a function that gets a copy for nil calls.
type nilCallee struct {
	fd       *ast.FuncDecl
	file     *ast.File
	param    *types.Var
	index    int           // of the parameter
	branches []*ast.IfStmt // if param != nil { … }, in order
	used     bool          // param has a use outside the branches
	name     string
}

// expandNilCalls gives the new files, their texts and the originals of the copies, by name. They are
// nil if there is no such call.
func expandNilCalls(fset *token.FileSet, info *types.Info, files []*ast.File, srcs map[string][]byte) ([]*ast.File, map[string][]byte, map[string]string) {
	decls := map[*types.Func]*nilCallee{}
	names := map[string]bool{}
	hasText := func(f *ast.File) bool {
		src, ok := srcs[fset.File(f.Pos()).Name()]
		return ok && !bytes.Contains(src, []byte("//line ")) && !bytes.Contains(src, []byte("/*line "))
	}
	for _, f := range files {
		ast.Inspect(f, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok {
				names[id.Name] = true
			}
			return true
		})
		for _, d := range f.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && fd.Recv == nil && fd.Body != nil && hasText(f) {
				if fn, ok := info.Defs[fd.Name].(*types.Func); ok {
					decls[fn] = &nilCallee{fd: fd, file: f}
				}
			}
		}
	}
	calls := map[*ast.File][]*ast.CallExpr{}
	originals := map[string]string{}
	callees := map[*ast.CallExpr]*nilCallee{}
	copies := map[*ast.File][]*nilCallee{}
	for _, f := range files {
		if !hasText(f) {
			continue
		}
		for _, d := range f.Decls {
			ast.Inspect(d, func(n ast.Node) bool {
				c, ok := n.(*ast.CallExpr)
				if !ok || c.Ellipsis.IsValid() {
					return true
				}
				id := calleeIdent(c)
				if id == nil {
					return true
				}
				fn, ok := info.Uses[id].(*types.Func)
				if !ok || decls[fn.Origin()] == nil {
					return true
				}
				k := decls[fn.Origin()].forCall(info, fn.Origin(), c)
				if k == nil {
					return true
				}
				if k.name == "" {
					k.name = k.fd.Name.Name + "Nil"
					for i := 2; names[k.name]; i++ {
						k.name = fmt.Sprintf("%sNil%d", k.fd.Name.Name, i)
					}
					names[k.name], originals[k.name] = true, k.fd.Name.Name
					copies[k.file] = append(copies[k.file], k)
				}
				calls[f], callees[c] = append(calls[f], c), k
				return false
			})
		}
	}
	if len(callees) == 0 {
		return nil, nil, nil
	}
	out, texts := slices.Clone(files), maps.Clone(srcs)
	for i, f := range files {
		if len(calls[f]) == 0 && len(copies[f]) == 0 {
			continue
		}
		tf := fset.File(f.Pos())
		w := &liftText{src: srcs[tf.Name()], tf: tf}
		pos := f.FileStart
		for _, c := range calls[f] {
			k := callees[c]
			id := calleeIdent(c)
			w.copy(pos, id.Pos())
			w.write(k.name, id.Pos())
			w.copy(id.End(), c.Lparen+1)
			for i, a := range c.Args {
				if i != k.index {
					w.copy(a.Pos(), a.End())
					w.write(", ", a.End())
				}
			}
			pos = c.Rparen
		}
		w.copy(pos, f.FileEnd)
		for _, k := range copies[f] {
			k.write(w, info)
		}
		n, err := parser.ParseFile(fset, tf.Name(), w.out.String(), parser.ParseComments)
		if err != nil {
			return nil, nil, nil
		}
		w.mapLines(fset.File(n.Pos()))
		out[i], texts[tf.Name()] = n, []byte(w.out.String())
	}
	return out, texts, originals
}

// forCall gives k if the call c of fn gives nil for a parameter with the branches, or nil.
func (k *nilCallee) forCall(info *types.Info, fn *types.Func, c *ast.CallExpr) *nilCallee {
	sig := fn.Signature()
	if sig.Variadic() || len(c.Args) != sig.Params().Len() {
		return nil
	}
	if k.param != nil {
		if isNil(info, c.Args[k.index]) {
			return k
		}
		return nil
	}
	// A contract is about the function with the parameter. A //lean:trusted function has no body in
	// the model, so it needs no copy.
	if k.fd.Doc != nil && slices.ContainsFunc(k.fd.Doc.List, func(l *ast.Comment) bool { return strings.HasPrefix(l.Text, "//lean:") }) {
		return nil
	}
	for i, a := range c.Args {
		p := sig.Params().At(i)
		if isNil(info, a) && k.find(info, p) {
			k.param, k.index = p, i
			return k
		}
	}
	return nil
}

// find finds the branches for the parameter p, and tells if the copy is the same program.
func (k *nilCallee) find(info *types.Info, p *types.Var) bool {
	k.branches, k.used = nil, false
	is := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		return ok && info.Uses[id] == p
	}
	ok, value := true, false
	ast.Inspect(k.fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.BlockStmt:
			for _, s := range n.List {
				if s, isIf := s.(*ast.IfStmt); isIf && s.Init == nil && s.Else == nil {
					if b, isB := ast.Unparen(s.Cond).(*ast.BinaryExpr); isB && b.Op == token.NEQ && (is(b.X) && isNil(info, b.Y) || is(b.Y) && isNil(info, b.X)) {
						k.branches = append(k.branches, s)
						value = value || assignsMethod(info, s.Body, is)
					}
				}
			}
		case *ast.IfStmt:
			if slices.Contains(k.branches, n) {
				return false
			}
		case *ast.AssignStmt:
			ok = ok && !slices.ContainsFunc(n.Lhs, is)
		case *ast.RangeStmt:
			ok = ok && !(n.Key != nil && is(n.Key)) && !(n.Value != nil && is(n.Value))
		case *ast.UnaryExpr:
			ok = ok && !(n.Op == token.AND && is(n.X))
		case *ast.Ident:
			k.used = k.used || info.Uses[n] == p
		}
		return ok
	})
	slices.SortFunc(k.branches, func(a, b *ast.IfStmt) int { return int(a.Pos() - b.Pos()) })
	return ok && value
}

// assignsMethod tells if n has an assignment p = x.m of a method with a pointer receiver, which is an
// error (methodValue), where is tells if an expression is p.
func assignsMethod(info *types.Info, n ast.Node, is func(ast.Expr) bool) (found bool) {
	ast.Inspect(n, func(n ast.Node) bool {
		as, ok := n.(*ast.AssignStmt)
		if !ok || len(as.Lhs) != len(as.Rhs) {
			return !found
		}
		for i, l := range as.Lhs {
			sel, ok := ast.Unparen(as.Rhs[i]).(*ast.SelectorExpr)
			if !ok || !is(l) {
				continue
			}
			if s := info.Selections[sel]; s != nil && s.Kind() == types.MethodVal {
				r := s.Obj().(*types.Func).Signature().Recv()
				found = found || isPtr(r.Type())
			}
		}
		return !found
	})
	return found
}

// write writes the copy at the end of the file of w.
func (k *nilCallee) write(w *liftText, info *types.Info) {
	fd := k.fd
	w.write("\n", fd.Pos())
	w.write("func "+k.name, fd.Pos())
	w.copy(fd.Name.End(), fd.Type.Params.Opening+1)
	var ty ast.Expr
	for _, f := range fd.Type.Params.List {
		names := slices.DeleteFunc(slices.Clone(f.Names), func(id *ast.Ident) bool { return info.Defs[id] == k.param })
		if len(names) < len(f.Names) {
			ty = f.Type
		}
		if len(names) == 0 {
			continue
		}
		for i, id := range names {
			if i > 0 {
				w.write(", ", id.Pos())
			}
			w.copy(id.Pos(), id.End())
		}
		w.write(" ", f.Type.Pos())
		w.copy(f.Type.Pos(), f.Type.End())
		w.write(", ", f.Type.End())
	}
	w.copy(fd.Type.Params.Closing, fd.Body.Lbrace+1)
	if k.used {
		w.write(" var "+k.param.Name()+" ", fd.Body.Lbrace)
		w.copy(ty.Pos(), ty.End())
		w.write(";", fd.Body.Lbrace)
	}
	pos := fd.Body.Lbrace + 1
	for _, b := range k.branches {
		w.copy(pos, b.Pos())
		w.blank(b.Pos(), b.End())
		pos = b.End()
	}
	w.copy(pos, fd.Body.Rbrace+1)
	w.write("\n", fd.Body.Rbrace)
}
