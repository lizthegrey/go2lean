package translate

import (
	"bytes"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// Range over an iterator of the program (issue #1750).
//
//	func (l *List) All() iter.Seq[int] {
//		return func(yield func(int) bool) { …; if !yield(x) { return }; … }
//	}
//
//	for x := range l.All() { if x < 0 { break }; n += x }
//
// Go calls the iterator with the body of the loop as yield. expandIters writes
// that in the source:
//
//	func (l *List) AllIter(yield func(int) bool) { …; if !yield(x) { return }; … }
//
//	l.AllIter(func(x int) bool { if x < 0 { return false }; n += x; return true })
//
// and expandLitArgs (closurearg.go) makes a copy of AllIter for the literal. A
// range over a function or a method value that is the iterator itself
// (range l.Walk) needs no new function.
//
// The two Go programs are the same:
//
//   - The function that gives the iterator is one return statement with the
//     function literal, so nothing runs between the evaluation of the arguments
//     and the iterator.
//   - continue is return true, and break is return false. return e sets
//     variables for the results, gives false, and the function returns them after
//     the iterator, as Go does.
//   - Go panics if the iterator calls yield after it gave false, or after the
//     loop. So the iterator, and each function that it gives yield to, only
//     calls it (yieldOnly), with no defer, go or literal. If the body has a break
//     or a return, the iterator must also return at once when yield gives false
//     (stopsAtOnce).

// iterLoop is a range over an iterator, to rewrite.
type iterLoop struct {
	loop *ast.RangeStmt
	// seq is the function that gives the iterator, and lit its literal. Both
	// are nil if the range is over the iterator itself.
	seq  *ast.FuncDecl
	call *ast.CallExpr // the call of seq
	lit  *ast.FuncLit
	sig  *types.Signature // of yield
	name string           // of the new function
	// The variables for a return in the body.
	returns  bool
	returned string
	results  []string
}

// expandIters rewrites the ranges over an iterator of the program, and those over
// strings.Lines and slices.Chunk (stdloop.go). It gives nil if there is none, the
// names of the new functions, and the places of the ranges.
func expandIters(fset *token.FileSet, pkg *types.Package, info *types.Info, files []*ast.File, srcs map[string][]byte, skip map[token.Pos]bool) (*liftResult, []string, []token.Pos) {
	all := newExpander(fset, pkg, info, files, srcs)
	system := systemReach(info, files)
	var made []string
	var at []token.Pos
	res := &liftResult{files: slices.Clone(files), funcs: map[string]*liftedFunc{}, srcs: map[string][]byte{}, copied: map[*ast.File][]liftSeg{}}
	iters := map[*ast.FuncDecl]string{} // the new function for each seq
	// The new text of each file up to pos, and the functions to add to it: each
	// of them is in the file of the function that gives the iterator.
	type newFile struct {
		x    *argExpander
		w    *liftText
		pos  token.Pos
		tail []*iterLoop
	}
	texts := map[*token.File]*newFile{}
	for _, file := range files {
		if x, w, ok := all.at(file); ok {
			texts[w.tf] = &newFile{x: x, w: w, pos: file.FileStart}
		}
	}
	for _, file := range files {
		nf := texts[fset.File(file.Pos())]
		if nf == nil {
			continue
		}
		x, w, pos := nf.x, nf.w, nf.pos
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body == nil || system[info.Defs[fd.Name]] || docHas(fd.Doc, "//lean:trusted") {
				continue
			}
			l := &lifter{pkg: pkg, info: info, fset: fset, file: file, src: x.src, fd: fd, names: x.names}
			if l.parents() {
				continue
			}
			taken := map[string]bool{}
			end := token.NoPos
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				r, ok := n.(*ast.RangeStmt)
				if !ok || r.Pos() < end || skip[r.Pos()] {
					return true
				}
				if s := x.stdLoop(l, r); s != nil {
					from := x.above(r)
					x.writeStdLoop(w, s, pos, from, taken)
					pos, end = r.End(), r.End()
					at = append(at, r.Pos())
					return false
				}
				it := x.iterLoop(l, r)
				if it == nil {
					return true
				}
				if it.seq != nil {
					if iters[it.seq] == "" {
						iters[it.seq] = x.fresh(it.seq.Name.Name+"Iter", map[string]bool{})
						x.names[iters[it.seq]] = true
						made = append(made, iters[it.seq])
						to := texts[fset.File(it.seq.Pos())]
						to.tail = append(to.tail, it)
					}
					it.name = iters[it.seq]
				}
				if it.returns {
					base := iterBase(it)
					it.returned = x.fresh(base+"Returned", taken)
					for j := range it.results {
						name := base + "Result"
						if len(it.results) > 1 {
							name += string(rune('0' + j%10))
						}
						it.results[j] = x.fresh(name, taken)
					}
				}
				from := r.Pos()
				if it.returns {
					from = x.above(r)
				}
				w.copy(pos, from)
				x.writeIterVars(w, l, it, from)
				w.copy(from, r.Pos())
				x.writeIterLoop(w, l, it)
				pos, end = r.End(), r.End()
				at = append(at, r.Pos())
				return false
			})
		}
		nf.pos = pos
	}
	for i, file := range files {
		nf := texts[fset.File(file.Pos())]
		if nf == nil || nf.pos == file.FileStart && len(nf.tail) == 0 {
			continue
		}
		w := nf.w
		w.copy(nf.pos, file.FileEnd)
		for _, it := range nf.tail {
			nf.x.writeIterFunc(w, it)
		}
		f, err := parser.ParseFile(fset, w.tf.Name(), w.out.String(), parser.ParseComments)
		if err != nil {
			return nil, nil, at
		}
		w.mapLines(fset.File(f.Pos()))
		res.files[i], res.srcs[w.tf.Name()] = f, []byte(w.out.String())
		res.copied[f] = w.segs
	}
	if len(at) == 0 {
		return nil, nil, nil
	}
	return res, made, at
}

// above gives the place for variables of the loop r: before the comments that are
// directly before it on lines of their own.
func (x *argExpander) above(r *ast.RangeStmt) token.Pos {
	g := x.commentsOf(r)
	if g == nil {
		return r.Pos()
	}
	from := x.fset.File(g.Pos()).Offset(g.Pos())
	line := x.src[bytes.LastIndexByte(x.src[:from], '\n')+1 : from]
	if len(bytes.TrimSpace(line)) > 0 {
		return r.Pos() // a comment after code
	}
	return g.Pos()
}

// iterBase gives the start of the names of the variables of a loop.
func iterBase(it *iterLoop) string {
	e := it.loop.X
	if it.call != nil {
		e = it.call.Fun
	}
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		return e.Name
	case *ast.SelectorExpr:
		return e.Sel.Name
	}
	return "loop"
}

// iterLoop tells how to rewrite the loop r, or gives nil.
func (x *argExpander) iterLoop(l *lifter, r *ast.RangeStmt) *iterLoop {
	seqSig, ok := x.info.TypeOf(r.X).Underlying().(*types.Signature)
	if !ok || seqSig.Params().Len() != 1 || seqSig.Results().Len() != 0 {
		return nil
	}
	yield, ok := seqSig.Params().At(0).Type().Underlying().(*types.Signature)
	if !ok {
		return nil
	}
	if _, at := l.block(r); at < 0 {
		return nil // a label on the loop
	}
	it := &iterLoop{loop: r, sig: yield}
	var body *ast.BlockStmt // of the iterator
	var param *types.Var    // yield in it
	var self *ast.FuncDecl
	switch e := ast.Unparen(r.X).(type) {
	case *ast.CallExpr:
		fn, _ := callArgs(x.info, e)
		if fn == nil || x.decls[fn] == nil || e.Ellipsis.IsValid() || !x.plainFunc(fn) {
			return nil
		}
		fd := x.decls[fn]
		if len(fd.Body.List) != 1 {
			return nil
		}
		ret, ok := fd.Body.List[0].(*ast.ReturnStmt)
		if !ok || len(ret.Results) != 1 {
			return nil
		}
		lit, ok := ast.Unparen(ret.Results[0]).(*ast.FuncLit)
		if !ok || len(lit.Type.Params.List) != 1 || len(lit.Type.Params.List[0].Names) != 1 {
			return nil
		}
		param, _ = x.info.Defs[lit.Type.Params.List[0].Names[0]].(*types.Var)
		if param == nil {
			return nil
		}
		for _, p := range allParams(fn.Type().(*types.Signature)) {
			if p.Name() == param.Name() {
				return nil // yield hides a parameter
			}
		}
		it.seq, it.call, it.lit, body = fd, e, lit, lit.Body
	case *ast.Ident, *ast.SelectorExpr:
		var id *ast.Ident
		if s, ok := e.(*ast.SelectorExpr); ok {
			if sel := x.info.Selections[s]; sel == nil || sel.Kind() != types.MethodVal || len(sel.Index()) != 1 {
				return nil
			}
			id = s.Sel
		} else {
			id = e.(*ast.Ident)
		}
		fn, ok := x.info.Uses[id].(*types.Func)
		if !ok || x.decls[fn.Origin()] == nil || !x.plainFunc(fn) {
			return nil
		}
		self = x.decls[fn.Origin()]
		if len(self.Type.Params.List) != 1 || len(self.Type.Params.List[0].Names) != 1 {
			return nil
		}
		body, param = self.Body, fn.Type().(*types.Signature).Params().At(0)
	default:
		return nil
	}
	if !x.yieldOnly(body, param, map[*types.Var]bool{}) || !x.bodyOK(l, it) {
		return nil
	}
	if x.leaves(r.Body) && !x.stopsAtOnce(body, param) {
		return nil
	}
	for i := range yield.Params().Len() {
		if !l.typeOK(yield.Params().At(i).Type()) {
			return nil
		}
	}
	return it
}

// plainFunc tells if fn has no type parameters and no variadic one.
func (x *argExpander) plainFunc(fn *types.Func) bool {
	sig := fn.Type().(*types.Signature)
	return sig.TypeParams().Len() == 0 && sig.RecvTypeParams().Len() == 0 && !sig.Variadic() &&
		(sig.Recv() == nil || !types.IsInterface(sig.Recv().Type())) && !docHas(x.decls[fn].Doc, "//lean:trusted")
}

// yieldOnly tells if the code only calls yield, or gives it to a function of the
// file that does the same. It has no literal, defer or go statement, so no call
// of yield can run after the iterator, or after a panic in the loop.
func (x *argExpander) yieldOnly(body *ast.BlockStmt, yield *types.Var, seen map[*types.Var]bool) bool {
	if seen[yield] {
		return true
	}
	seen[yield] = true
	ok := true
	fine := map[*ast.Ident]bool{}
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit, *ast.DeferStmt, *ast.GoStmt:
			ok = false
		case *ast.CallExpr:
			if id, isID := ast.Unparen(n.Fun).(*ast.Ident); isID && x.info.Uses[id] == yield {
				fine[id] = true
			}
			for i, a := range n.Args {
				id, isID := ast.Unparen(a).(*ast.Ident)
				if !isID || x.info.Uses[id] != yield {
					continue
				}
				fn, _ := callArgs(x.info, n)
				if fn == nil || x.decls[fn] == nil || !x.plainFunc(fn) {
					ok = false
					return false
				}
				ok = ok && x.yieldOnly(x.decls[fn].Body, fn.Type().(*types.Signature).Params().At(i), seen)
				fine[id] = true
			}
		case *ast.Ident:
			if x.info.Uses[n] == yield && !fine[n] {
				ok = false
			}
		}
		return ok
	})
	return ok
}

// stopsAtOnce tells if the iterator returns when yield gives false: each use of
// yield is if !yield(…) { return }, or a call that is its last statement.
func (x *argExpander) stopsAtOnce(body *ast.BlockStmt, yield *types.Var) bool {
	calls := map[*ast.CallExpr]bool{}
	isYield := func(e ast.Expr) *ast.CallExpr {
		c, ok := ast.Unparen(e).(*ast.CallExpr)
		if !ok {
			return nil
		}
		if id, ok := ast.Unparen(c.Fun).(*ast.Ident); !ok || x.info.Uses[id] != yield {
			return nil
		}
		return c
	}
	if n := len(body.List); n > 0 {
		if s, ok := body.List[n-1].(*ast.ExprStmt); ok {
			if c := isYield(s.X); c != nil {
				calls[c] = true
			}
		}
	}
	ok := true
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.IfStmt:
			not, isNot := ast.Unparen(n.Cond).(*ast.UnaryExpr)
			if !isNot || not.Op != token.NOT || len(n.Body.List) != 1 {
				return true
			}
			if _, isRet := n.Body.List[0].(*ast.ReturnStmt); !isRet {
				return true
			}
			if c := isYield(not.X); c != nil {
				calls[c] = true
			}
		case *ast.CallExpr:
			if isYield(n) != nil && !calls[n] {
				ok = false
			}
			for _, a := range n.Args {
				if id, isID := ast.Unparen(a).(*ast.Ident); isID && x.info.Uses[id] == yield {
					ok = false // a function that says with its result that it stopped
				}
			}
		}
		return ok
	})
	return ok
}

// jumps calls f for each statement of the body of a loop that leaves the body:
// a return, and a break or a continue of the loop.
func jumps(body *ast.BlockStmt, f func(ast.Stmt)) {
	var walk func(n ast.Node, brk, cont bool)
	walk = func(n ast.Node, brk, cont bool) {
		ast.Inspect(n, func(m ast.Node) bool {
			if m == n {
				return true
			}
			switch m := m.(type) {
			case *ast.FuncLit:
				return false
			case *ast.ForStmt, *ast.RangeStmt:
				walk(m, false, false)
				return false
			case *ast.SwitchStmt, *ast.TypeSwitchStmt, *ast.SelectStmt:
				walk(m, false, cont)
				return false
			case *ast.ReturnStmt:
				f(m)
			case *ast.BranchStmt:
				if m.Label == nil && (m.Tok == token.BREAK && brk || m.Tok == token.CONTINUE && cont) {
					f(m)
				}
			}
			return true
		})
	}
	walk(body, true, true)
}

// leaves tells if the body can stop the loop.
func (x *argExpander) leaves(body *ast.BlockStmt) bool {
	found := false
	jumps(body, func(s ast.Stmt) {
		b, ok := s.(*ast.BranchStmt)
		found = found || !ok || b.Tok == token.BREAK
	})
	return found
}

// bodyOK tells if the body of the loop can be a function literal, and finds the
// results that a return in it needs.
func (x *argExpander) bodyOK(l *lifter, it *iterLoop) bool {
	r := it.loop
	if r.Tok == token.ASSIGN {
		return false // the loop sets variables of the code around it
	}
	ok := true
	ast.Inspect(r.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.DeferStmt, *ast.LabeledStmt:
			ok = false // a defer runs at the end of the function around the loop
		case *ast.BranchStmt:
			ok = ok && n.Label == nil && n.Tok != token.GOTO
		case *ast.CallExpr:
			if id, isID := ast.Unparen(n.Fun).(*ast.Ident); isID {
				if b, isB := x.info.Uses[id].(*types.Builtin); isB && b.Name() == "recover" {
					ok = false
				}
			}
		}
		return ok
	})
	if !ok {
		return false
	}
	jumps(r.Body, func(s ast.Stmt) {
		if _, isRet := s.(*ast.ReturnStmt); isRet {
			it.returns = true
		}
	})
	if !it.returns {
		return true
	}
	res := x.resultsAt(l, r)
	if res.Len() > 0 && res.At(0).Name() != "" {
		return false
	}
	for i := range res.Len() {
		if !l.typeOK(res.At(i).Type()) {
			return false
		}
		it.results = append(it.results, "")
	}
	return true
}

// resultsAt gives the results of the function or the literal that has n.
func (x *argExpander) resultsAt(l *lifter, n ast.Node) *types.Tuple {
	for ; n != nil; n = l.parent[n] {
		if lit, ok := n.(*ast.FuncLit); ok {
			return x.info.TypeOf(lit).(*types.Signature).Results()
		}
	}
	return x.info.Defs[l.fd.Name].(*types.Func).Type().(*types.Signature).Results()
}

// writeIterVars writes the variables for a return in the body.
func (x *argExpander) writeIterVars(w *liftText, l *lifter, it *iterLoop, at token.Pos) {
	if !it.returns {
		return
	}
	w.write("var "+it.returned+" bool\n", at)
	res := x.resultsAt(l, it.loop)
	for i, n := range it.results {
		w.write("var "+n+" "+l.typeText(res.At(i).Type())+"\n", at)
	}
}

// writeIterLoop writes the call of the iterator with the body of the loop.
func (x *argExpander) writeIterLoop(w *liftText, l *lifter, it *iterLoop) {
	r := it.loop
	if it.call == nil {
		w.copy(r.X.Pos(), r.X.End())
		w.write("(", r.X.End())
	} else {
		id := calleeIdent(it.call)
		w.copy(it.call.Pos(), id.Pos())
		w.write(it.name, id.Pos())
		w.write("(", it.call.Lparen)
		for _, a := range it.call.Args {
			w.copy(a.Pos(), a.End())
			w.write(", ", a.End())
		}
	}
	w.write("func(", r.Pos())
	params := map[string]bool{}
	for i := range it.sig.Params().Len() {
		var id *ast.Ident
		if e := []ast.Expr{r.Key, r.Value}[i]; e != nil {
			id, _ = e.(*ast.Ident)
		}
		if id != nil {
			w.copy(id.Pos(), id.End())
			params[id.Name] = true
		} else {
			w.write("_", r.Pos())
		}
		w.write(" "+l.typeText(it.sig.Params().At(i).Type())+", ", r.Pos())
	}
	w.write(") bool ", r.Pos())
	// The body of the loop is a block in the scope of its variables, and that of
	// a function is in the scope of its parameters: x := x needs a block.
	block := false
	for _, s := range r.Body.List {
		if a, ok := s.(*ast.AssignStmt); ok && a.Tok == token.DEFINE {
			for _, e := range a.Lhs {
				if id, ok := e.(*ast.Ident); ok && params[id.Name] && x.info.Defs[id] != nil {
					block = true
				}
			}
		}
		if d, ok := s.(*ast.DeclStmt); ok {
			ast.Inspect(d, func(n ast.Node) bool {
				if id, ok := n.(*ast.Ident); ok && params[id.Name] && x.info.Defs[id] != nil {
					block = true
				}
				return true
			})
		}
	}
	w.write("{", r.Body.Lbrace)
	if block {
		w.write("{", r.Body.Lbrace)
	}
	pos := r.Body.Lbrace + 1
	jumps(r.Body, func(s ast.Stmt) {
		w.copy(pos, s.Pos())
		pos = s.End()
		switch s := s.(type) {
		case *ast.BranchStmt:
			if s.Tok == token.CONTINUE {
				w.write("return true", s.Pos())
			} else {
				w.write("return false", s.Pos())
			}
		case *ast.ReturnStmt:
			if len(s.Results) > 0 {
				w.write(strings.Join(it.results, ", ")+" = ", s.Pos())
				w.copy(s.Results[0].Pos(), s.Results[len(s.Results)-1].End())
				w.write("\n", s.Pos())
			}
			w.write(it.returned+" = true\nreturn false", s.Pos())
		}
	})
	w.copy(pos, r.Body.Rbrace)
	if block {
		w.write("}", r.Body.Rbrace)
	}
	last := len(r.Body.List) - 1
	if ends := last >= 0 && isReturn(r.Body.List[last]); !ends || block {
		w.write("\nreturn true", r.Body.Rbrace)
	}
	w.write("\n})", r.Body.Rbrace)
	if it.returns {
		w.write("\nif "+it.returned+" {\nreturn "+strings.Join(it.results, ", ")+"\n}", r.Body.Rbrace)
	}
}

func isReturn(s ast.Stmt) bool {
	_, ok := s.(*ast.ReturnStmt)
	return ok
}

// writeIterFunc writes the function of the iterator: the one that gives it,
// with yield as its last parameter.
func (x *argExpander) writeIterFunc(w *liftText, it *iterLoop) {
	fd, at := it.seq, it.seq.Type.Pos()
	w.write("\n\n", at)
	if fd.Doc != nil {
		// What the function needs, the iterator needs too. Its other lines are
		// about the result.
		for _, d := range fd.Doc.List {
			if kind, _, ok := cutDirective(d); ok && kind == "requires" {
				w.copy(d.Pos(), d.End())
				w.write("\n", d.End())
			}
		}
	}
	w.write("func ", at)
	if fd.Recv != nil {
		w.copy(fd.Recv.Pos(), fd.Recv.End())
		w.write(" ", at)
	}
	w.write(it.name+"(", fd.Name.Pos())
	for _, f := range fd.Type.Params.List {
		if len(f.Names) == 0 {
			w.write("_ ", f.Pos())
		}
		w.copy(f.Pos(), f.End())
		w.write(", ", f.End())
	}
	p := it.lit.Type.Params.List[0]
	w.copy(p.Pos(), p.End())
	w.write(") ", at)
	w.copy(it.lit.Body.Pos(), it.lit.Body.End())
	w.write("\n", it.lit.Body.End())
}

// dropUnused leaves out the functions of names that no other code uses: those of
// expandIters that have a copy for each literal.
func dropUnused(files []*ast.File, info *types.Info, names []string) []*ast.File {
	out := slices.Clone(files)
	for i, f := range files {
		for _, d := range f.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || !slices.Contains(names, fd.Name.Name) {
				continue
			}
			used := false
			for id, o := range info.Uses {
				used = used || o == info.Defs[fd.Name] && !within(fd, id.Pos())
			}
			if used {
				continue
			}
			g := *out[i]
			g.Decls = slices.DeleteFunc(slices.Clone(g.Decls), func(e ast.Decl) bool { return e == d })
			g.Comments = slices.DeleteFunc(slices.Clone(g.Comments), func(c *ast.CommentGroup) bool { return within(fd, c.Pos()) || c == fd.Doc })
			out[i] = &g
		}
	}
	return out
}
