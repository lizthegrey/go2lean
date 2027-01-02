package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// Range over strings.Lines and slices.Chunk (issue #45). Each is a loop of Go
// that gives the same elements, so expandIters writes that loop in the source,
// and no new model is needed:
//
//	for line := range strings.Lines(s) { … }
//	for _, line := range strings.SplitAfter(s, "\n") { if line == "" { break }; … }
//
// Each part of SplitAfter but the last one ends with a line break, so the only
// part that can be empty is the last one, and Lines does not give it.
//
//	for c := range slices.Chunk(s, n) { … }
//	var chunkOf, chunkLen = s, n
//	if chunkLen < 1 { panic("cannot be less than 1") }
//	for chunkAt := 0; chunkAt < len(chunkOf); {
//		chunkEnd := len(chunkOf)
//		if chunkLen < chunkEnd-chunkAt { chunkEnd = chunkAt + chunkLen }
//		c := chunkOf[chunkAt:chunkEnd:chunkEnd]
//		chunkAt = chunkEnd
//		…
//	}
//
// chunkAt changes before the body, so continue needs no change. A body with a
// defer statement keeps the range, which is an error.

// stdLoop is a range over one of the two, to rewrite.
type stdLoop struct {
	loop  *ast.RangeStmt
	call  *ast.CallExpr
	pkg   ast.Expr   // strings or slices in the call
	v     *ast.Ident // the variable of the loop, or nil
	chunk bool
	block bool // the body declares a name of v again
}

// stdLoop tells how to rewrite the loop r, or gives nil.
func (x *argExpander) stdLoop(l *lifter, r *ast.RangeStmt) *stdLoop {
	c, ok := ast.Unparen(r.X).(*ast.CallExpr)
	if !ok || r.Value != nil {
		return nil
	}
	if id, ok := r.Key.(*ast.Ident); r.Tok == token.ASSIGN && (!ok || id.Name != "_") {
		return nil // the loop sets a variable of the code around it
	}
	fn, _ := callArgs(x.info, c)
	if fn == nil || fn.Pkg() == nil || len(c.Args) != fn.Type().(*types.Signature).Params().Len() {
		return nil // or the arguments are the results of one call
	}
	s := &stdLoop{loop: r, call: c}
	switch fn.FullName() {
	case "strings.Lines":
	case "slices.Chunk":
		s.chunk = true
		if _, at := l.block(r); at < 0 {
			return nil // a label on the loop: there is no place for the variables
		}
	default:
		return nil
	}
	fun := ast.Unparen(c.Fun)
	if i, ok := fun.(*ast.IndexExpr); ok {
		fun = i.X
	} else if i, ok := fun.(*ast.IndexListExpr); ok {
		fun = i.X
	}
	sel, ok := fun.(*ast.SelectorExpr)
	if !ok {
		return nil // import . "strings"
	}
	defers := false
	ast.Inspect(r.Body, func(n ast.Node) bool {
		if _, ok := n.(*ast.DeferStmt); ok {
			defers = true
		}
		_, lit := n.(*ast.FuncLit)
		return !lit
	})
	if defers {
		// Go 1.24 and 1.25 can compile it wrong: in a literal that is called at
		// once, func() { for range seq { defer func() { n++ }() } }(), the deferred
		// call does not change n.
		return nil
	}
	s.pkg = sel.X
	if id, ok := r.Key.(*ast.Ident); ok && id.Name != "_" {
		s.v = id
		if b := x.info.Scopes[r.Body]; b != nil {
			s.block = b.Lookup(id.Name) != nil
		}
	}
	// The names of the new text mean what they mean in Go.
	if s.chunk {
		scope := x.pkg.Scope().Innermost(r.Pos())
		for _, n := range []string{"len", "panic", "int"} {
			if _, o := scope.LookupParent(n, r.Pos()); o == nil || o.Parent() != types.Universe {
				return nil
			}
		}
	}
	return s
}

// writeStdLoop writes the loop. from is the place of the lines before it, and
// pos the end of the text that is already there. taken has the new names of the
// function.
func (x *argExpander) writeStdLoop(w *liftText, s *stdLoop, pos, from token.Pos, taken map[string]bool) {
	r := s.loop
	name := func() {
		w.copy(s.v.Pos(), s.v.End())
	}
	if !s.chunk {
		w.copy(pos, r.Pos())
		w.write("for _, ", r.Pos())
		line := ""
		if s.v != nil {
			line = s.v.Name
			name()
		} else {
			line = x.fresh("line", taken)
			w.write(line, r.Pos())
		}
		w.write(" := range ", r.Pos())
		w.copy(s.pkg.Pos(), s.pkg.End())
		w.write(".SplitAfter(", s.pkg.End())
		w.copy(s.call.Args[0].Pos(), s.call.Args[0].End())
		w.write(", \"\\n\") {\nif "+line+" == \"\" {\nbreak\n}\n", r.Body.Lbrace)
		w.copy(r.Body.Lbrace+1, r.End())
		return
	}
	of, size := x.fresh("chunkOf", taken), x.fresh("chunkLen", taken)
	at, end := x.fresh("chunkAt", taken), x.fresh("chunkEnd", taken)
	w.copy(pos, from)
	// One statement: Go does not say if it reads t.s before or after a call in the
	// other argument, and the checks of the order see it as in the call.
	w.write("var "+of+", "+size+" = ", from)
	w.copy(s.call.Args[0].Pos(), s.call.Args[0].End())
	n, end1 := s.call.Args[1], ""
	w.write(", ", from)
	if x.info.Types[n].Value != nil {
		w.write("int(", from) // a constant such as 'a' has another type here
		end1 = ")"
	}
	w.copy(n.Pos(), n.End())
	w.write(end1, from)
	w.write("\nif "+size+" < 1 {\npanic(\"cannot be less than 1\")\n}\n", r.Pos())
	w.copy(from, r.Pos())
	w.writeAbove("//lean:invariant 0 <= "+at+" && "+at+" <= len("+of+")\n", r.Pos())
	w.writeAbove("//lean:decreases len("+of+") - "+at+"\n", r.Pos())
	w.write("for "+at+" := 0; "+at+" < len("+of+"); {\n", r.Pos())
	w.write(end+" := len("+of+")\nif "+size+" < "+end+"-"+at+" {\n"+end+" = "+at+" + "+size+"\n}\n", r.Pos())
	if s.v != nil {
		name()
		w.write(" := "+of+"["+at+":"+end+":"+end+"]\n", s.v.End())
	}
	w.write(at+" = "+end+"\n", r.Pos())
	if s.block {
		w.write("{", r.Body.Lbrace)
	}
	w.copy(r.Body.Lbrace+1, r.Body.Rbrace)
	if s.block {
		w.write("}\n", r.Body.Rbrace)
	}
	w.copy(r.Body.Rbrace, r.End())
}
