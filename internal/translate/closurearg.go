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
	"strconv"
	"strings"
)

// Function literals that are an argument of a call (issue #1750).
//
// liftClosures makes a function of a literal that changes the variables around
// it if the function only calls it. A literal that is an argument is not one of
// these:
//
//	t.Each(func(x int) { n += x })
//
// But if Each only calls its parameter, this is the same program with a copy of
// Each for the literal:
//
//	EachFunc := func(x int) { n += x }
//	EachWith := func(t T) { …; EachFunc(x); … }
//	EachWith(t)
//
// expandLitArgs makes this rewrite in the Go source, and then liftClosures sees
// two literals that the function only calls. So all that has to be right here is
// that the two Go programs are the same:
//
//   - The literal is made a little earlier, before the statement that has the
//     call. Nothing can see that: it captures variables and not values, and the
//     same variables, since each of them is declared before the statement.
//   - The copy runs the body of the called function with the same arguments,
//     evaluated in the same order, the receiver first. The body names only
//     things of the package, which mean the same at the place of the copy, and
//     imports: if the called function is in another file, the file of the call
//     gets the imports that it does not have.
//   - The parameter is only called in the body, or given to a function that is
//     copied too, so each use of it is a call of the literal.
//
// A line //lean:callee ensures E before the statement is a line //lean:ensures E
// of the copy of the called function, and //lean:callee invariant E is one of
// its loop. The other //lean: lines there are the contract of the literal. The
// copy has a proof of its own, so no line can make something false known.
//
// If liftClosures does not lift each literal that this makes, the call stays as
// it was, and checkClosure gives its error for the code of the user.

// litArg is a call with a literal as an argument, to rewrite.
type litArg struct {
	call *ast.CallExpr
	stmt ast.Stmt // the copies go before it
	lit  *ast.FuncLit
	// fn is the variable of the literal, and copies the functions to copy, a
	// function before the ones that use it. The last one is the called one.
	fn     string
	copies []*calleeCopy
	calls  bool // a copy calls the literal: Go has no unused variables
	// imports are those that the copies need and the file does not have.
	imports map[string]string
	// lines are the //lean:callee lines before the statement: they go to the
	// copy of the called function.
	lines   []*ast.Comment
	written int // how many of lines are in the copy
}

// calleeCopy is the copy of a function for a literal.
type calleeCopy struct {
	fd    *ast.FuncDecl
	param int    // the index of the function parameter
	name  string // the variable of the copy
	// self tells if the function calls itself.
	self bool
	// rename gives new names to the variables of the function that have the
	// name of a variable around the literal.
	rename map[types.Object]string
}

// argExpander rewrites the calls of one file (see at).
type argExpander struct {
	pkg   *types.Package
	info  *types.Info
	fset  *token.FileSet
	file  *ast.File
	src   []byte
	decls map[*types.Func]*ast.FuncDecl // the functions of the package
	names map[string]bool               // the identifiers of the package
	texts map[*token.File]fileText      // the files of the package
	// imports are the imports that the copies of functions of other files need
	// and the file does not have: the paths by the names.
	imports map[string]string
}

// fileText is a file with its text.
type fileText struct {
	file *ast.File
	src  []byte
}

// newExpander makes an argExpander for the files that have a text. Its file is
// not set.
func newExpander(fset *token.FileSet, pkg *types.Package, info *types.Info, files []*ast.File, srcs map[string][]byte) *argExpander {
	x := &argExpander{pkg: pkg, info: info, fset: fset, decls: map[*types.Func]*ast.FuncDecl{}, names: map[string]bool{}, texts: map[*token.File]fileText{}}
	for _, f := range files {
		ast.Inspect(f, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok {
				x.names[id.Name] = true
			}
			return true
		})
		tf := fset.File(f.Pos())
		src, ok := srcs[tf.Name()]
		if !ok || bytes.Contains(src, []byte("//line ")) || bytes.Contains(src, []byte("/*line ")) {
			continue
		}
		x.texts[tf] = fileText{f, src}
		for _, d := range f.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && fd.Body != nil {
				if fn, ok := info.Defs[fd.Name].(*types.Func); ok {
					x.decls[fn] = fd
				}
			}
		}
	}
	return x
}

// at gives x for the calls of a file, and its new text, or false.
func (x *argExpander) at(file *ast.File) (*argExpander, *liftText, bool) {
	tf := x.fset.File(file.Pos())
	t, ok := x.texts[tf]
	if !ok {
		return nil, nil, false
	}
	y := *x
	y.file, y.src, y.imports = file, t.src, map[string]string{}
	return &y, &liftText{src: t.src, tf: tf, from: func(pos token.Pos) (*token.File, []byte) {
		tf := x.fset.File(pos)
		return tf, x.texts[tf].src
	}}, true
}

// fileOf gives the file that has pos.
func (x *argExpander) fileOf(pos token.Pos) fileText { return x.texts[x.fset.File(pos)] }

// importsOf adds to need the packages that n names and that the file of the
// calls does not import, and tells if each name of a package can mean the same
// at the place at.
func (x *argExpander) importsOf(n ast.Node, scope *types.Scope, at token.Pos, need map[string]string) bool {
	ok := true
	ast.Inspect(n, func(n ast.Node) bool {
		id, isID := n.(*ast.Ident)
		if !isID {
			return ok
		}
		if o, isPkg := x.info.Uses[id].(*types.PkgName); isPkg {
			ok = ok && x.importAt(o, scope, at, need)
		}
		return ok
	})
	return ok
}

// importAt tells if the name of the import o can mean the same at the place at,
// with an import in need if the file has none.
func (x *argExpander) importAt(o *types.PkgName, scope *types.Scope, at token.Pos, need map[string]string) bool {
	path := o.Imported().Path()
	_, p := scope.LookupParent(o.Name(), at)
	if p != nil {
		q, ok := p.(*types.PkgName)
		return ok && q.Imported() == o.Imported()
	}
	if s, ok := x.imports[o.Name()]; ok && s != path {
		return false
	}
	need[o.Name()] = path
	return true
}

// writeImports writes the new imports after the package clause, and gives the
// place where the text goes on.
func (x *argExpander) writeImports(w *liftText) token.Pos {
	pos := x.file.FileStart
	if len(x.imports) == 0 {
		return pos
	}
	at := x.file.Name.End()
	w.copy(pos, at)
	for _, n := range slices.Sorted(maps.Keys(x.imports)) {
		w.write("\nimport "+n+" "+strconv.Quote(x.imports[n]), at)
	}
	return at
}

// expandLitArgs rewrites the calls with a literal as an argument that
// liftClosures can then lift, but not those with a key in skip. It gives the
// new files as liftClosures does, and for each rewritten call the names of the
// functions that liftClosures must make, by the key of the call.
func expandLitArgs(fset *token.FileSet, pkg *types.Package, info *types.Info, files []*ast.File, srcs map[string][]byte, skip map[string]bool) (*liftResult, map[string][]string) {
	all := newExpander(fset, pkg, info, files, srcs)
	system := systemReach(info, files)
	writers := paramWriters(info, files)
	made := map[string][]string{}
	res := &liftResult{files: slices.Clone(files), funcs: map[string]*liftedFunc{}, srcs: map[string][]byte{}, copied: map[*ast.File][]liftSeg{}}
	for i, file := range files {
		x, w, ok := all.at(file)
		if !ok {
			continue
		}
		// First all the calls, because the imports are at the start.
		args := map[*ast.FuncDecl][]*litArg{}
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body == nil || system[info.Defs[fd.Name]] || docHas(fd.Doc, "//lean:trusted") {
				continue
			}
			l := &lifter{pkg: pkg, info: info, fset: fset, file: file, src: x.src, fd: fd, names: x.names, writers: writers}
			l.parents()
			if a := x.find(l, skip); len(a) > 0 {
				args[fd] = a
			}
		}
		if len(args) == 0 {
			continue
		}
		pos := x.writeImports(w)
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok {
				continue
			}
			for _, a := range args[fd] {
				at := x.before(a.stmt)
				if g := x.groupOf(a); g != nil {
					// Without the //lean:callee lines, which can be in each place,
					// the last line of the literal is on the line before it.
					w.copy(pos, g.Pos())
					pos = g.End()
					own := slices.DeleteFunc(slices.Clone(g.List), func(c *ast.Comment) bool { return slices.Contains(a.lines, c) })
					for i, c := range own {
						if i == len(own)-1 {
							w.writeAbove(c.Text, a.stmt.Pos())
						} else {
							w.write(c.Text+"\n", c.Pos())
						}
					}
				}
				w.copy(pos, at)
				x.write(w, a)
				if a.written != len(a.lines) {
					// A line of the user must not get lost: without the copy, it is an error.
					return nil, map[string][]string{x.key(a.call): nil}
				}
				w.copy(at, a.call.Pos())
				x.writeCall(w, a)
				pos = a.call.End()
				for _, n := range append([]string{a.fn}, copyNames(a.copies)...) {
					made[x.key(a.call)] = append(made[x.key(a.call)], declName(fd)+"_"+n)
				}
			}
		}
		w.copy(pos, file.FileEnd)
		f, err := parser.ParseFile(fset, w.tf.Name(), w.out.String(), parser.ParseComments)
		if err != nil {
			return nil, nil
		}
		w.mapLines(fset.File(f.Pos()))
		res.files[i], res.srcs[w.tf.Name()] = f, []byte(w.out.String())
		res.copied[f] = w.segs
	}
	if len(made) == 0 {
		return nil, nil
	}
	return res, made
}

func copyNames(cs []*calleeCopy) []string {
	var out []string
	for _, c := range cs {
		out = append(out, c.name)
	}
	return out
}

// key names a call in each new text of a file: it is the place in the Go file of
// the user, which each text keeps (liftText.mapLines). The place in the text is
// another one each time.
func (x *argExpander) key(c *ast.CallExpr) string { return x.fset.Position(c.Pos()).String() }

// find gives the calls of the function of l to rewrite, in the order of the
// text. Two of them never overlap.
func (x *argExpander) find(l *lifter, skip map[string]bool) []*litArg {
	var out []*litArg
	end := token.NoPos // of the last statement with a call
	taken := map[string]bool{}
	ast.Inspect(l.fd.Body, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		if !ok || skip[x.key(c)] || c.Ellipsis.IsValid() {
			return true
		}
		a := x.litArg(l, c)
		if a == nil || a.stmt.Pos() < end {
			return true
		}
		end = a.stmt.End()
		maps.Copy(x.imports, a.imports)
		// The names are only taken for a call that is rewritten.
		base := calleeIdent(c).Name
		a.fn = x.fresh(base+"Func", taken)
		for _, k := range a.copies {
			k.name = x.fresh(k.fd.Name.Name+"With", taken)
		}
		out = append(out, a)
		return false
	})
	return out
}

// fresh gives base, or base with a number, that is not a name of the package or
// in taken, and adds it to taken. Only the names of one function are in taken,
// so the names of its models do not change with the other functions.
func (x *argExpander) fresh(base string, taken map[string]bool) string {
	name := base
	for i := 2; x.names[name] || taken[name]; i++ {
		name = fmt.Sprintf("%s%d", base, i)
	}
	taken[name] = true
	return name
}

// litArg tells how to rewrite the call c, or gives nil.
func (x *argExpander) litArg(l *lifter, c *ast.CallExpr) *litArg {
	if l.started(c) {
		return nil // its arguments are evaluated before it runs
	}
	at := -1
	for i, e := range c.Args {
		if _, ok := ast.Unparen(e).(*ast.FuncLit); ok {
			if at >= 0 {
				return nil // two literals
			}
			at = i
		}
	}
	fn, _ := callArgs(x.info, c)
	if at < 0 || fn == nil || x.decls[fn] == nil || !x.receiverOK(c, fn) {
		return nil
	}
	a := &litArg{call: c, lit: ast.Unparen(c.Args[at]).(*ast.FuncLit), imports: map[string]string{}}
	if a.stmt = l.statement(c); a.stmt == nil {
		return nil
	}
	// Only a literal that checkClosure rejects.
	k := &liftedLit{lit: a.lit}
	l.lits = []*liftedLit{k}
	l.keep(func(*liftedLit) bool { return true })
	l.captures()
	l.keepSync = true
	needed := len(k.caps) > 0 && l.needed(k)
	l.lits = nil
	l.keep(func(*liftedLit) bool { return true })
	if !needed {
		return nil
	}
	// Each name of the literal means the same before the statement.
	if !x.sameNames(a.lit, a.stmt.Pos(), a.imports, func(o types.Object) bool { return within(a.lit, o.Pos()) }) {
		return nil
	}
	around := map[string]bool{}
	for _, v := range k.caps {
		around[v.Name()] = true
	}
	if !x.calleeLines(a, x.decls[fn]) {
		return nil
	}
	// The contract of the literal names variables around it too.
	if g := x.commentsOf(a.stmt); g != nil {
		for _, d := range g.List {
			if _, _, ok := calleeLine(d); ok {
				continue
			}
			for _, n := range l.contractNames(d, nil) {
				if v, ok := n.obj.(*types.Var); ok && l.isLocal(v) {
					around[n.name] = true
				}
			}
		}
	}
	if !x.copies(a, x.decls[fn], at, around, map[*ast.FuncDecl]bool{}) || !a.calls {
		return nil
	}
	return a
}

// calleeLines finds the //lean:callee lines before the statement, and tells if
// the copy of fd can have them.
func (x *argExpander) calleeLines(a *litArg, fd *ast.FuncDecl) bool {
	if g := x.commentsOf(a.stmt); g != nil {
		for _, c := range g.List {
			kind, text, ok := calleeLine(c)
			if !ok {
				continue
			}
			switch kind {
			case "requires", "ensures":
			case "invariant", "decreases":
				if theLoop(fd) == nil {
					return false // no loop, or it is not clear which one
				}
			default:
				return false
			}
			if text == "" || x.before(a.stmt) != a.stmt.Pos() {
				return false // a call in the head of a loop: the lines are those of the loop
			}
			a.lines = append(a.lines, c)
		}
	}
	return true
}

// groupOf gives the comments that have the //lean:callee lines of a, or nil.
func (x *argExpander) groupOf(a *litArg) *ast.CommentGroup {
	if len(a.lines) == 0 {
		return nil
	}
	for _, g := range x.file.Comments {
		if slices.Contains(g.List, a.lines[0]) {
			return g
		}
	}
	return nil
}

// calleeLine gives the parts of a comment //lean:callee kind text.
func calleeLine(c *ast.Comment) (kind, text string, ok bool) {
	k, rest, ok := cutDirective(c)
	if !ok || k != "callee" {
		return "", "", false
	}
	kind, text, _ = strings.Cut(strings.TrimSpace(rest), " ")
	return kind, strings.TrimSpace(text), true
}

// theLoop gives the loop of a function that has only one, or nil.
func theLoop(fd *ast.FuncDecl) ast.Stmt {
	var loops []ast.Stmt
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.ForStmt:
			loops = append(loops, n)
		case *ast.RangeStmt:
			loops = append(loops, n)
		}
		return true
	})
	if len(loops) != 1 {
		return nil
	}
	return loops[0]
}

// statement gives the statement that has n and is in a list of statements.
func (l *lifter) statement(n ast.Node) ast.Stmt {
	for ; n != nil; n = l.parent[n] {
		switch s := n.(type) {
		case *ast.FuncLit:
			return nil
		case ast.Stmt:
			if _, at := l.block(s); at >= 0 {
				return s
			}
		}
	}
	return nil
}

// receiverOK tells if the receiver of a call can be the first argument of the
// copy: x, &x or *x for the operand x.
func (x *argExpander) receiverOK(c *ast.CallExpr, fn *types.Func) bool {
	sig := fn.Type().(*types.Signature)
	if sig.TypeParams().Len() > 0 || sig.RecvTypeParams().Len() > 0 {
		return false
	}
	if sig.Recv() == nil {
		return true
	}
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return false
	}
	s := x.info.Selections[sel]
	if s == nil || s.Kind() != types.MethodVal || len(s.Index()) != 1 || types.IsInterface(s.Recv()) {
		return false
	}
	if isPtr(s.Recv()) && !isPtr(sig.Recv().Type()) {
		// Go reads *x at the call, and it can panic. Another argument with an
		// effect would make the order of the two matter.
		return !slices.ContainsFunc(c.Args, func(e ast.Expr) bool { return hasCallOutsideLit(x.info, e) })
	}
	return true
}

func isPtr(t types.Type) bool {
	_, ok := t.Underlying().(*types.Pointer)
	return ok
}

// hasCallOutsideLit tells if e has a call that is not in a function literal.
func hasCallOutsideLit(info *types.Info, e ast.Expr) bool {
	found := false
	ast.Inspect(e, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if tv := info.Types[n.Fun]; !tv.IsType() {
				found = true
			}
		case *ast.UnaryExpr:
			found = found || n.Op == token.ARROW
		}
		return !found
	})
	return found
}

// sameNames tells if each name in n that is not declared in it means the same
// at the place at.
// need gets the imports that the file does not have.
func (x *argExpander) sameNames(n ast.Node, at token.Pos, need map[string]string, own func(types.Object) bool) bool {
	scope := x.pkg.Scope().Innermost(at)
	if scope == nil {
		return false
	}
	ok := true
	ast.Inspect(n, func(n ast.Node) bool {
		id, isID := n.(*ast.Ident)
		if !isID || !ok {
			return ok
		}
		o := x.info.Uses[id]
		if o == nil || own(o) {
			return true
		}
		if v, isVar := o.(*types.Var); isVar && v.IsField() {
			return true
		}
		if f, isFunc := o.(*types.Func); isFunc && f.Type().(*types.Signature).Recv() != nil {
			return true
		}
		if o.Pkg() != nil && o.Pkg() != x.pkg {
			return true // pkg.Name: the name of the package is checked
		}
		if q, isPkg := o.(*types.PkgName); isPkg {
			ok = x.importAt(q, scope, at, need)
			return ok
		}
		_, p := scope.LookupParent(id.Name, at)
		ok = p == o
		return ok
	})
	return ok
}

// contractImports tells if each package that a //lean: line of fd names is the
// same one at the place at. A missing import cannot be added for a comment: Go
// would say that it is not used.
func (x *argExpander) contractImports(fd *ast.FuncDecl, at token.Pos) bool {
	f := x.fileOf(fd.Pos())
	if f.file == x.file {
		return true
	}
	l := &lifter{pkg: x.pkg, info: x.info, fset: x.fset, file: f.file, src: f.src, fd: fd}
	from, to := x.pkg.Scope().Innermost(fd.Body.Lbrace+1), x.pkg.Scope().Innermost(at)
	for _, g := range f.file.Comments {
		if g != fd.Doc && !within(fd.Body, g.Pos()) {
			continue
		}
		for _, d := range g.List {
			for _, n := range l.contractNames(d, nil) {
				_, o := from.LookupParent(n.name, fd.Body.Lbrace+1)
				p, isPkg := o.(*types.PkgName)
				if !isPkg {
					continue
				}
				_, o = to.LookupParent(n.name, at)
				if q, ok := o.(*types.PkgName); !ok || q.Imported() != p.Imported() {
					return false
				}
			}
		}
	}
	return true
}

// copies adds the copy of fd, whose parameter param gets the literal, and of
// the functions that it gives the parameter to. It tells if the parameter is
// only called in them. busy has the functions that are not complete.
func (x *argExpander) copies(a *litArg, fd *ast.FuncDecl, param int, around map[string]bool, busy map[*ast.FuncDecl]bool) bool {
	for _, k := range a.copies {
		if k.fd == fd {
			return k.param == param
		}
	}
	fn := x.info.Defs[fd.Name].(*types.Func)
	sig := fn.Type().(*types.Signature)
	if busy[fd] || sig.Variadic() || sig.TypeParams().Len() > 0 || sig.RecvTypeParams().Len() > 0 || docHas(fd.Doc, "//lean:trusted") {
		return false
	}
	if x.fileOf(fd.Pos()).file.GoVersion != x.file.GoVersion {
		return false // a //go:build go1.21 line: the variable of a loop means another thing
	}
	busy[fd] = true
	defer delete(busy, fd)
	p := sig.Params().At(param)
	if _, ok := p.Type().Underlying().(*types.Signature); !ok {
		return false
	}
	k := &calleeCopy{fd: fd, param: param, rename: map[types.Object]string{}}
	inside := func(o types.Object) bool { return within(fd, o.Pos()) }
	if !x.sameNames(fd.Body, a.stmt.Pos(), a.imports, inside) || !x.sameNames(fd.Type, a.stmt.Pos(), a.imports, inside) ||
		fd.Recv != nil && !x.sameNames(fd.Recv, a.stmt.Pos(), a.imports, inside) {
		return false
	}
	if !x.contractImports(fd, a.stmt.Pos()) {
		return false
	}
	called := map[*ast.Ident]bool{}
	ok := true
	var stack []ast.Node
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		switch n := n.(type) {
		case *ast.FuncLit, *ast.DeferStmt, *ast.GoStmt, *ast.LabeledStmt:
			ok = false // not seen in the survey, and harder to check
		case *ast.BranchStmt:
			ok = ok && n.Tok != token.GOTO
		case *ast.CallExpr:
			if b, isID := ast.Unparen(n.Fun).(*ast.Ident); isID {
				if x.info.Uses[b] == p {
					called[b], a.calls = true, true
				} else if o, isB := x.info.Uses[b].(*types.Builtin); isB && o.Name() == "recover" {
					ok = false
				}
			}
			for i, e := range n.Args {
				id, isID := ast.Unparen(e).(*ast.Ident)
				if !isID || x.info.Uses[id] != p {
					continue
				}
				g, _ := callArgs(x.info, n)
				if g == nil || x.decls[g] == nil || !x.receiverOK(n, g) {
					ok = false
				} else if x.decls[g] == fd {
					k.self = true
					ok = ok && i == param
				} else {
					ok = ok && x.copies(a, x.decls[g], i, around, busy)
				}
				called[id] = true
			}
		case *ast.Ident:
			if x.info.Uses[n] == p && !called[n] {
				ok = false // stored, compared, returned or set
			}
		case *ast.TypeSwitchStmt:
			if s, isA := n.Assign.(*ast.AssignStmt); isA && around[s.Lhs[0].(*ast.Ident).Name] {
				ok = false // one name for a variable in each case
			}
		}
		return ok
	})
	if !ok {
		return false
	}
	// liftClosures gives the captured variables to the copy, so a variable of
	// the function with one of their names gets another one.
	taken := map[string]bool{}
	ast.Inspect(fd, func(n ast.Node) bool {
		if ty, isType := n.(*ast.FuncType); isType && ty != fd.Type {
			return false // the names in a function type mean nothing
		}
		if id, isID := n.(*ast.Ident); isID {
			if v, isVar := x.info.Defs[id].(*types.Var); isVar && !v.IsField() && v != p && around[v.Name()] && k.rename[v] == "" {
				k.rename[v] = x.fresh(v.Name()+"In", taken)
			}
		}
		return true
	})
	a.copies = append(a.copies, k)
	return true
}

// before gives the place for the copies: before the statement, and before the
// contract of a loop, which stays with the loop. Another //lean: comment before
// the statement is the contract of the literal.
func (x *argExpander) before(s ast.Stmt) token.Pos {
	inner := s
	for {
		l, ok := inner.(*ast.LabeledStmt)
		if !ok {
			break
		}
		inner = l.Stmt
	}
	switch inner.(type) {
	case *ast.ForStmt, *ast.RangeStmt:
	default:
		return s.Pos()
	}
	if g := x.commentsOf(s); g != nil {
		return g.Pos()
	}
	return s.Pos()
}

// commentsOf gives the comments that end on the line before s: the last ones
// before it in the text, because the copies of a function have the same lines.
func (x *argExpander) commentsOf(s ast.Stmt) *ast.CommentGroup {
	f, tf := x.fileOf(s.Pos()), x.fset.File(s.Pos())
	at := tf.Offset(s.Pos())
	if line := f.src[bytes.LastIndexByte(f.src[:at], '\n')+1 : at]; len(bytes.TrimSpace(line)) > 0 {
		return nil // other code on its line, so the comment is that of the code
	}
	var last *ast.CommentGroup
	for _, g := range f.file.Comments {
		if g.End() <= s.Pos() && directlyBefore(x.fset, g.End(), s.Pos()) {
			last = g
		}
	}
	return last
}

// write writes the literal and the copies.
func (x *argExpander) write(w *liftText, a *litArg) {
	at := a.lit.Pos()
	w.write(a.fn+" := ", at)
	w.copy(a.lit.Pos(), a.lit.End())
	w.write("\n", at)
	for _, k := range a.copies {
		at := k.fd.Pos()
		if k.fd.Doc != nil {
			at = k.fd.Type.Pos()
		}
		if k.self {
			w.write("var "+k.name+" func", at)
			x.params(w, k)
			w.write("\n", at)
		}
		if k.fd.Doc != nil {
			x.doc(w, k)
		}
		if k == a.copies[len(a.copies)-1] {
			for _, c := range a.lines {
				if kind, text, _ := calleeLine(c); kind == "requires" || kind == "ensures" {
					// On the line before the function, as its doc comment.
					x.line(w, a, kind, text, at)
				}
			}
		}
		if k.self {
			w.write(k.name+" = func", at)
		} else {
			w.write(k.name+" := func", at)
		}
		x.params(w, k)
		w.write(" ", at)
		x.render(w, a, k, k.fd.Body)
		w.write("\n", k.fd.End())
	}
}

// line writes a line of the caller in the copy, on the line before the place at.
func (x *argExpander) line(w *liftText, a *litArg, kind, text string, at token.Pos) {
	w.writeAbove("//lean:"+kind+" "+text+"\n", at)
	a.written++
}

// params writes the parameters of the copy, the receiver first, and the
// results.
func (x *argExpander) params(w *liftText, k *calleeCopy) {
	w.write("(", k.fd.Type.Pos())
	field := func(names []*ast.Ident, ty ast.Expr) {
		for i, id := range names {
			if i > 0 {
				w.write(", ", id.Pos())
			}
			x.ident(w, k, id)
		}
		if len(names) == 0 {
			w.write("_", ty.Pos())
		}
		w.write(" ", ty.Pos())
		w.copy(ty.Pos(), ty.End())
		w.write(", ", ty.Pos())
	}
	if k.fd.Recv != nil {
		f := k.fd.Recv.List[0]
		field(f.Names, f.Type)
	}
	i := 0
	for _, f := range k.fd.Type.Params.List {
		names := f.Names
		n := max(len(names), 1)
		if k.param >= i && k.param < i+n {
			names = slices.Concat(names[:k.param-i], names[k.param-i+1:])
			if len(names) == 0 {
				i += n
				continue
			}
		}
		i += n
		field(names, f.Type)
	}
	w.write(")", k.fd.Type.Pos())
	if r := k.fd.Type.Results; r != nil {
		w.write(" (", r.Pos())
		for _, f := range r.List {
			for j, id := range f.Names {
				if j > 0 {
					w.write(", ", id.Pos())
				}
				x.ident(w, k, id)
			}
			w.write(" ", f.Pos())
			w.copy(f.Type.Pos(), f.Type.End())
			w.write(", ", f.Pos())
		}
		w.write(")", r.Pos())
	}
}

func (x *argExpander) ident(w *liftText, k *calleeCopy, id *ast.Ident) {
	if s := k.rename[x.info.Defs[id]]; s != "" {
		w.write(s, id.Pos())
		return
	}
	w.copy(id.Pos(), id.End())
}

// doc writes the //lean: lines of the function that do not name the parameter
// of the literal. The copy has a proof of its own, so a line that is left out
// makes less known, and nothing false.
func (x *argExpander) doc(w *liftText, k *calleeCopy) {
	for _, d := range k.fd.Doc.List {
		if _, _, ok := cutDirective(d); ok {
			if s, ok := x.contract(d, k); ok {
				w.write(s+"\n", d.Pos())
			}
		}
	}
}

// contract gives a //lean: comment of the function for the copy, and false if
// it names the parameter of the literal.
func (x *argExpander) contract(d *ast.Comment, k *calleeCopy) (string, bool) {
	f := x.fileOf(k.fd.Pos())
	l := &lifter{pkg: x.pkg, info: x.info, fset: x.fset, file: f.file, src: f.src, fd: k.fd}
	sig := x.info.Defs[k.fd.Name].(*types.Func).Type().(*types.Signature)
	p := sig.Params().At(k.param)
	at := token.NoPos
	if !within(k.fd.Body, d.Pos()) {
		at = k.fd.Body.Lbrace + 1
	}
	var out strings.Builder
	last := 0
	for _, n := range l.contractNames(d, nil) {
		o := n.obj
		if at.IsValid() {
			if s := x.pkg.Scope().Innermost(at); s != nil {
				_, o = s.LookupParent(n.name, at)
			}
		}
		if o == p {
			return "", false
		}
		if s := k.rename[o]; s != "" {
			out.WriteString(d.Text[last:n.offset] + s)
			last = n.offset + len(n.name)
		}
	}
	return out.String() + d.Text[last:], true
}

// render writes the body of the copy: a call of the parameter is a call of the
// literal, and a call that gets the parameter is a call of a copy.
func (x *argExpander) render(w *liftText, a *litArg, k *calleeCopy, body ast.Node) {
	sig := x.info.Defs[k.fd.Name].(*types.Func).Type().(*types.Signature)
	p := sig.Params().At(k.param)
	var edits []liftEdit
	replace := func(from, to token.Pos, s string) {
		edits = append(edits, liftEdit{from, to, func() { w.write(s, from) }})
	}
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.CallExpr:
			for i, e := range n.Args {
				if id, ok := ast.Unparen(e).(*ast.Ident); ok && x.info.Uses[id] == p {
					g, _ := callArgs(x.info, n)
					for _, t := range a.copies {
						if t.fd == x.decls[g] {
							edits = append(edits, x.callEdits(w, n, t.name, i)...)
						}
					}
					// The other arguments and the receiver have edits of
					// their own.
					if sel, ok := ast.Unparen(n.Fun).(*ast.SelectorExpr); ok {
						ast.Inspect(sel.X, func(m ast.Node) bool { return x.idents(m, p, a, k, replace) })
					}
					for j, e := range n.Args {
						if j != i {
							ast.Inspect(e, func(m ast.Node) bool { return x.idents(m, p, a, k, replace) })
						}
					}
					return false
				}
			}
		default:
			return x.idents(n, p, a, k, replace)
		}
		return true
	})
	for _, g := range x.fileOf(body.Pos()).file.Comments {
		if within(body, g.Pos()) {
			for _, c := range g.List {
				s, ok := x.contract(c, k)
				if !ok {
					s = "//"
				}
				if s != c.Text {
					replace(c.Pos(), c.End(), s)
				}
			}
		}
	}
	if loop := theLoop(k.fd); loop != nil && k == a.copies[len(a.copies)-1] {
		from := loop.Pos()
		if g := x.commentsOf(loop); g != nil {
			from = g.Pos()
		}
		// Before the edits of the lines that the loop has: of two edits at one
		// place, the first one that is not empty hides the others.
		var lines []liftEdit
		for _, c := range a.lines {
			if kind, text, _ := calleeLine(c); kind == "invariant" || kind == "decreases" {
				lines = append(lines, liftEdit{from, from, func() { x.line(w, a, kind, text, loop.Pos()) }})
			}
		}
		edits = append(lines, edits...)
	}
	slices.SortStableFunc(edits, func(a, b liftEdit) int { return int(a.from - b.from) })
	pos := body.Pos()
	for _, e := range edits {
		if e.from < pos {
			continue
		}
		w.copy(pos, e.from)
		e.put()
		pos = e.to
	}
	w.copy(pos, body.End())
}

func (x *argExpander) idents(n ast.Node, p types.Object, a *litArg, k *calleeCopy, replace func(from, to token.Pos, s string)) bool {
	id, ok := n.(*ast.Ident)
	if !ok {
		return true
	}
	o := x.info.Uses[id]
	if o == nil {
		o = x.info.Defs[id]
	}
	if o == nil {
		return true
	}
	if o == p {
		replace(id.Pos(), id.End(), a.fn)
	} else if s := k.rename[o]; s != "" {
		replace(id.Pos(), id.End(), s)
	}
	return true
}

// callEdits makes the call c a call of the copy name: the receiver is the first
// argument, and the argument at is left out.
func (x *argExpander) callEdits(w *liftText, c *ast.CallExpr, name string, at int) []liftEdit {
	var out []liftEdit
	put := func(from, to token.Pos, s string) {
		out = append(out, liftEdit{from, to, func() { w.write(s, from) }})
	}
	g, _ := callArgs(x.info, c)
	recv := g.Type().(*types.Signature).Recv()
	first := c.Lparen + 1
	if recv == nil {
		put(c.Fun.Pos(), c.Fun.End(), name)
	} else {
		sel := ast.Unparen(c.Fun).(*ast.SelectorExpr)
		has, want := isPtr(x.info.TypeOf(sel.X)), isPtr(recv.Type())
		op, end := "", ""
		switch {
		case has && !want:
			op, end = "*(", ")"
		case !has && want:
			op, end = "&(", ")"
		}
		put(c.Pos(), sel.X.Pos(), name+"("+op)
		if len(c.Args) > 1 {
			end += ", "
		}
		put(sel.X.End(), first, end)
	}
	// The argument, and the comma after it, or before it if it is the last.
	from, to := c.Args[at].Pos(), c.Args[at].End()
	if at+1 < len(c.Args) {
		to = c.Args[at+1].Pos()
	} else {
		if at > 0 {
			from = c.Args[at-1].End()
		}
		to = c.Rparen
	}
	put(from, to, "")
	return out
}

// writeCall writes the call of the last copy.
func (x *argExpander) writeCall(w *liftText, a *litArg) {
	at := slices.IndexFunc(a.call.Args, func(e ast.Expr) bool { return ast.Unparen(e) == ast.Expr(a.lit) })
	pos := a.call.Pos()
	for _, e := range x.callEdits(w, a.call, a.copies[len(a.copies)-1].name, at) {
		w.copy(pos, e.from)
		e.put()
		pos = e.to
	}
	w.copy(pos, a.call.End())
}

// liftLits makes functions of the literals of a package that change the
// variables around them: it makes a literal of the body of each range over an
// iterator (expandIters), then copies of the functions that get a literal as an
// argument (expandLitArgs), and then lifts the literals (liftClosures). check
// type-checks files. It gives the package as it was if there is nothing to
// do or a check fails.
func liftLits(fset *token.FileSet, pkg *types.Package, info *types.Info, files []*ast.File, srcs map[string][]byte, check func([]*ast.File) (*types.Package, *types.Info, error)) (*types.Package, *types.Info, []*ast.File, map[string][]byte, map[string]*liftedFunc) {
	// One pass for each level of loops in loops.
	var iters []string
	loops := false // a range has changed
	skip := map[token.Pos]bool{}
	for {
		x, made, at := expandIters(fset, pkg, info, files, srcs, skip)
		if x != nil {
			if xpkg, xinfo, err := check(x.files); err == nil && x.sameLifted(fset, xpkg, xinfo, pkg, info) {
				pkg, info, files, srcs = xpkg, xinfo, x.files, withTexts(srcs, x.srcs)
				iters, loops, skip = append(iters, made...), true, map[token.Pos]bool{}
				continue
			}
		}
		if len(at) == 0 {
			break
		}
		for _, p := range at {
			skip[p] = true
		}
	}
	changed := srcs
	pkg, info, files, lifted, funcs := liftArgs(fset, pkg, info, files, srcs, check)
	if lifted != nil {
		changed = lifted
	} else if !loops {
		changed = nil
	}
	return pkg, info, dropUnused(files, info, iters), changed, funcs
}

// withTexts gives the texts of srcs, with the new ones of add.
func withTexts(srcs, add map[string][]byte) map[string][]byte {
	out := maps.Clone(srcs)
	maps.Copy(out, add)
	return out
}

// liftArgs is liftLits after the ranges over an iterator.
func liftArgs(fset *token.FileSet, pkg *types.Package, info *types.Info, files []*ast.File, srcs map[string][]byte, check func([]*ast.File) (*types.Package, *types.Info, error)) (*types.Package, *types.Info, []*ast.File, map[string][]byte, map[string]*liftedFunc) {
	// A pass expands the calls that are not in a literal of another one, so there
	// is one pass for each level. skip has the calls that stay. Each round that
	// does not end the loop adds one, so its keys must be the same in each round.
	skip := map[string]bool{}
	for {
		xpkg, xinfo, xfiles, xsrcs := pkg, info, files, srcs
		made := map[string][]string{} // in all passes
		var failed map[string][]string
		for failed == nil {
			x, calls := expandLitArgs(fset, xpkg, xinfo, xfiles, xsrcs, skip)
			if len(calls) == 0 {
				break
			}
			failed = calls
			if x != nil {
				if npkg, ninfo, err := check(x.files); err == nil && x.sameLifted(fset, npkg, ninfo, xpkg, xinfo) {
					xpkg, xinfo, xfiles, xsrcs = npkg, ninfo, x.files, withTexts(xsrcs, x.srcs)
					maps.Copy(made, calls)
					failed = nil
				}
			}
		}
		if failed == nil {
			failed = made
			if l := liftClosures(fset, xpkg, xinfo, xfiles, xsrcs); l != nil {
				stay := maps.Clone(made)
				maps.DeleteFunc(stay, func(_ string, names []string) bool {
					return !slices.ContainsFunc(names, func(n string) bool { return l.funcs[n] == nil })
				})
				if len(stay) > 0 {
					failed = stay
				} else if lpkg, linfo, err := check(l.files); err == nil && l.sameLifted(fset, lpkg, linfo, xpkg, xinfo) {
					return lpkg, linfo, l.files, withTexts(xsrcs, l.srcs), l.funcs
				}
			}
		}
		if len(failed) == 0 {
			return pkg, info, files, nil, nil
		}
		for at := range failed {
			skip[at] = true
		}
	}
}
