package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// Labels, goto, and break and continue with a label (issue #998).
//
// The model has only loops that a break or a continue of their own leaves. So
// lowerJumps rewrites each function with a label to Go code without a goto,
// and Go type-checks the result. This is done before any analysis of the
// package, so each check of shared memory, of defer and of closures sees the
// loops that the jumps make: none of them has a rule of its own for a label.
//
// There are three rewrites, from the inside to the outside.
//
// A jump out of a loop sets a variable and leaves the loop, and the jump is
// done after the loop:
//
//	outer:                                for a {
//	for a {                                   jump := 0
//		for b {                               for b {
//			if c {                                if c {
//				continue outer                        jump = 1
//			}                       →                     break
//		}                                         }
//		X                                     }
//	}                                         if jump == 1 {
//	                                              continue
//	                                          }
//	                                          X
//	                                      }
//
// A goto to a later label skips the statements between:
//
//	if c {                                skip := 0
//		goto end                          if c {
//	}                                         skip = 1
//	X                               →     }
//	end:                                  if skip == 0 {
//	Y                                         X
//	                                      }
//	                                      Y
//
// A label that the code jumps back to starts a loop, to the end of the block.
// If the block has more labels after it, a variable holds the one to go on at,
// and each label is a point where the invariant must hold, also when the code
// comes to it without a goto:
//
//	one:                                  label := 1
//	X                                     for {
//	if c {                                    if label == 1 {
//		goto one                                  X
//	}                                             if c {
//	two:                                              label = 1
//	Y                               →                 continue
//	if d {                                        }
//		goto two                                  label = 2
//	}                                             continue
//	return                                    }
//	                                          Y
//	                                          if d {
//	                                              label = 2
//	                                              continue
//	                                          }
//	                                          return
//	                                      }
//
// The nodes keep their places in the text, so the order of the text is still
// the order that the analyses expect.

// jumpInfo says what lowerJumps did, for the translation of the loops.
type jumpInfo struct {
	// why gives, for a function with labels that are still there, the reason.
	why map[*ast.FuncDecl]string
	// orig gives the loop of the source for its copy in the new body.
	orig map[ast.Stmt]ast.Stmt
	// label is the label directly before a loop, by the loop of the source.
	label map[ast.Stmt]*ast.LabeledStmt
	// regions are the loops that the rewrite made for the labels that the
	// code jumps back to.
	regions map[ast.Stmt]*jumpRegion
	// exits are the jumps out of a loop.
	exits map[ast.Stmt]*loopExits
	// leaves are the breaks that start such a jump, and named the breaks with
	// a label that leave the innermost loop from a switch.
	leaves, named map[*ast.BranchStmt]bool
	// inRegion are the labels of the regions.
	inRegion map[*ast.LabeledStmt]bool
	// measured are the loops that a jump from an inner loop goes on with, by
	// the loop of the source: the jump must make the measure smaller.
	measured map[ast.Stmt]bool
}

// jumpRegion is a loop from a label to the end of its block.
type jumpRegion struct {
	labels []*ast.LabeledStmt
	at     *ast.Ident // the variable that holds the label, or nil for one label
}

// loopExits are the jumps out of a loop.
type loopExits struct {
	code *ast.Ident // the variable jump, or nil if the loop has no other end
	to   []jumpTarget
}

// jumpTarget is where a break, a continue or a goto goes.
type jumpTarget struct {
	tok   token.Token
	loop  ast.Stmt         // of a break or a continue: the loop of the source
	label *ast.LabeledStmt // of a goto
}

// lowerJumps rewrites the functions with labels. The caller type-checks the
// new bodies, and calls undo with the error if that fails.
func lowerJumps(pkg *types.Package, info *types.Info, files []*ast.File) (out *jumpInfo, undo func(error)) {
	out = &jumpInfo{
		why:      map[*ast.FuncDecl]string{},
		orig:     map[ast.Stmt]ast.Stmt{},
		label:    map[ast.Stmt]*ast.LabeledStmt{},
		regions:  map[ast.Stmt]*jumpRegion{},
		exits:    map[ast.Stmt]*loopExits{},
		leaves:   map[*ast.BranchStmt]bool{},
		named:    map[*ast.BranchStmt]bool{},
		inRegion: map[*ast.LabeledStmt]bool{},
		measured: map[ast.Stmt]bool{},
	}
	var system map[types.Object]bool
	old := map[*ast.FuncDecl]*ast.BlockStmt{}
	for _, file := range files {
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body == nil || docHas(fd.Doc, "//lean:trusted") || !hasLabel(fd.Body) {
				continue
			}
			if system == nil {
				system = systemReach(info, files)
			}
			if system[info.Defs[fd.Name]] {
				// The state machines have their own rules for jumps.
				out.why[fd] = "in the code of a //lean:system function"
				continue
			}
			l := &jumpLowerer{pkg: pkg, info: info, out: out, fd: fd, names: map[string]bool{},
				target: map[*ast.BranchStmt]jumpTarget{}, goal: map[*ast.LabeledStmt]bool{}}
			if body := l.lower(); body != nil {
				old[fd], fd.Body = fd.Body, body
			} else {
				out.why[fd] = l.why
			}
		}
	}
	if len(old) == 0 {
		return out, nil
	}
	return out, func(err error) {
		for fd, body := range old {
			fd.Body = body
			out.why[fd] = "the rewrite to loops failed: " + err.Error()
		}
	}
}

// hasLabel tells if a body has a label, not in a function literal: a literal
// has labels of its own.
func hasLabel(body *ast.BlockStmt) bool {
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		switch n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.LabeledStmt:
			found = true
		}
		return !found
	})
	return found
}

type jumpLowerer struct {
	pkg    *types.Package
	info   *types.Info
	out    *jumpInfo
	fd     *ast.FuncDecl
	names  map[string]bool
	target map[*ast.BranchStmt]jumpTarget
	goal   map[*ast.LabeledStmt]bool // the labels that a goto names
	why    string
}

func (l *jumpLowerer) fail(format string, args ...any) {
	if l.why == "" {
		l.why = fmt.Sprintf(format, args...)
	}
}

func (l *jumpLowerer) lower() *ast.BlockStmt {
	labels := map[string]*ast.LabeledStmt{}
	ast.Inspect(l.fd, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			l.names[id.Name] = true
		}
		return true
	})
	ast.Inspect(l.fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.LabeledStmt:
			labels[n.Label.Name] = n
		}
		return true
	})
	l.resolve(l.fd.Body, labels, nil)
	body := &ast.BlockStmt{Lbrace: l.fd.Body.Lbrace, Rbrace: l.fd.Body.Rbrace}
	body.List = l.list(l.fd.Body.List, nil, true)
	eachBranch(body.List, false, func(b *ast.BranchStmt, _ bool) []ast.Stmt {
		if _, ok := l.target[b]; ok {
			l.fail("a jump that the rewrite does not know")
		}
		return nil
	})
	if l.why != "" {
		return nil
	}
	return body
}

// around is a statement that a break or a continue can leave.
type around struct {
	stmt  ast.Stmt
	label string
	loop  bool
}

// resolve finds the target of each jump, other than a break without a label
// in a switch: it leaves only the switch.
func (l *jumpLowerer) resolve(n ast.Node, labels map[string]*ast.LabeledStmt, in []around) {
	name := ""
	var walk func(n ast.Node) bool
	enter := func(s ast.Stmt, body *ast.BlockStmt, loop bool) {
		inner := append(slices.Clone(in), around{s, name, loop})
		name = ""
		for _, c := range body.List {
			l.resolve(c, labels, inner)
		}
	}
	walk = func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.LabeledStmt:
			switch n.Stmt.(type) {
			case *ast.ForStmt, *ast.RangeStmt, *ast.SwitchStmt, *ast.TypeSwitchStmt, *ast.SelectStmt:
				name = n.Label.Name
			}
			ast.Inspect(n.Stmt, walk)
			return false
		case *ast.ForStmt:
			enter(n, n.Body, true)
			return false
		case *ast.RangeStmt:
			enter(n, n.Body, true)
			return false
		case *ast.SwitchStmt:
			enter(n, n.Body, false)
			return false
		case *ast.TypeSwitchStmt:
			enter(n, n.Body, false)
			return false
		case *ast.SelectStmt:
			enter(n, n.Body, false)
			return false
		case *ast.BranchStmt:
			switch n.Tok {
			case token.GOTO:
				to := labels[n.Label.Name]
				l.target[n] = jumpTarget{tok: token.GOTO, label: to}
				l.goal[to] = true
			case token.BREAK, token.CONTINUE:
				for i := len(in) - 1; i >= 0; i-- {
					a := in[i]
					if n.Tok == token.CONTINUE && !a.loop || n.Label != nil && n.Label.Name != a.label {
						continue
					}
					if a.loop {
						l.target[n] = jumpTarget{tok: n.Tok, loop: a.stmt}
					} else if n.Label != nil {
						l.fail("a break with the label of a switch or a select")
					}
					break
				}
			}
		}
		return true
	}
	ast.Inspect(n, walk)
}

// eachBranch calls fn for each jump in the list, not in a loop or a function
// literal in it. inSwitch tells if a switch in the list holds the jump. If fn
// gives statements, they take the place of the jump, and of what follows it
// in its block, which never runs.
func eachBranch(list []ast.Stmt, inSwitch bool, fn func(b *ast.BranchStmt, inSwitch bool) []ast.Stmt) []ast.Stmt {
	for i, s := range list {
		switch s := s.(type) {
		case *ast.BranchStmt:
			if r := fn(s, inSwitch); r != nil {
				return append(slices.Clone(list[:i]), r...)
			}
		case *ast.BlockStmt:
			s.List = eachBranch(s.List, inSwitch, fn)
		case *ast.IfStmt:
			s.Body.List = eachBranch(s.Body.List, inSwitch, fn)
			if s.Else != nil {
				eachBranch([]ast.Stmt{s.Else}, inSwitch, fn)
			}
		case *ast.SwitchStmt:
			eachClause(s.Body, fn)
		case *ast.TypeSwitchStmt:
			eachClause(s.Body, fn)
		case *ast.SelectStmt:
			eachClause(s.Body, fn)
		}
	}
	return list
}

func eachClause(body *ast.BlockStmt, fn func(b *ast.BranchStmt, inSwitch bool) []ast.Stmt) {
	for _, c := range body.List {
		switch c := c.(type) {
		case *ast.CaseClause:
			c.Body = eachBranch(c.Body, true, fn)
		case *ast.CommClause:
			c.Body = eachBranch(c.Body, true, fn)
		}
	}
}

// stmt gives the statements for s, in new nodes for each statement that holds
// others. The label of s is gone.
func (l *jumpLowerer) stmt(s ast.Stmt) []ast.Stmt {
	switch s := s.(type) {
	case *ast.LabeledStmt:
		switch s.Stmt.(type) {
		case *ast.ForStmt, *ast.RangeStmt:
			if !l.goal[s] {
				l.out.label[s.Stmt] = s
			}
		}
		return l.stmt(s.Stmt)
	case *ast.BlockStmt:
		return []ast.Stmt{l.block(s, nil)}
	case *ast.IfStmt:
		c := *s
		c.Body = l.block(s.Body, nil)
		if s.Else != nil {
			c.Else = l.stmt(s.Else)[0]
		}
		return []ast.Stmt{&c}
	case *ast.ForStmt:
		c := *s
		c.Body = l.block(s.Body, s)
		l.out.orig[&c] = s
		return l.leave(&c, s, c.Body)
	case *ast.RangeStmt:
		c := *s
		c.Body = l.block(s.Body, s)
		l.out.orig[&c] = s
		return l.leave(&c, s, c.Body)
	case *ast.SwitchStmt:
		c := *s
		c.Body = l.clauses(s.Body)
		return []ast.Stmt{&c}
	case *ast.TypeSwitchStmt:
		c := *s
		c.Body = l.clauses(s.Body)
		return []ast.Stmt{&c}
	case *ast.SelectStmt:
		c := *s
		c.Body = l.clauses(s.Body)
		return []ast.Stmt{&c}
	}
	return []ast.Stmt{s}
}

func (l *jumpLowerer) block(b *ast.BlockStmt, loop ast.Stmt) *ast.BlockStmt {
	return &ast.BlockStmt{Lbrace: b.Lbrace, List: l.list(b.List, loop, false), Rbrace: b.Rbrace}
}

func (l *jumpLowerer) clauses(b *ast.BlockStmt) *ast.BlockStmt {
	out := &ast.BlockStmt{Lbrace: b.Lbrace, Rbrace: b.Rbrace}
	for _, s := range b.List {
		switch s := s.(type) {
		case *ast.CaseClause:
			c := *s
			c.Body = l.list(s.Body, nil, false)
			out.List = append(out.List, &c)
		case *ast.CommClause:
			c := *s
			c.Body = l.list(s.Body, nil, false)
			out.List = append(out.List, &c)
		}
	}
	return out
}

// leave rewrites the jumps out of the loop s, a copy of the loop orig: s is
// its own orig if the rewrite made it.
func (l *jumpLowerer) leave(s, orig ast.Stmt, body *ast.BlockStmt) []ast.Stmt {
	x := &loopExits{}
	ends := false // the loop can end other than by a jump or a return
	if f, ok := s.(*ast.ForStmt); !ok || f.Cond != nil {
		ends = true
	}
	eachBranch(body.List, false, func(b *ast.BranchStmt, _ bool) []ast.Stmt {
		t, ok := l.target[b]
		switch {
		case !ok:
		case t.loop == orig:
			ends = ends || t.tok == token.BREAK
		case !slices.Contains(x.to, t):
			x.to = append(x.to, t)
		}
		return nil
	})
	pos, end := s.Pos(), s.End()
	var pre, post []ast.Stmt
	if len(x.to) > 1 || len(x.to) == 1 && ends {
		x.code = l.name("jump", pos)
		pre = append(pre, define(x.code, 0))
	}
	label := ""
	brk := func(b *ast.BranchStmt, inSwitch bool) *ast.BranchStmt {
		nb := &ast.BranchStmt{TokPos: b.TokPos, Tok: token.BREAK}
		if inSwitch {
			if label == "" {
				label = l.name("loop", pos).Name
			}
			nb.Label = &ast.Ident{NamePos: b.TokPos, Name: label}
			l.out.named[nb] = true
		}
		return nb
	}
	body.List = eachBranch(body.List, false, func(b *ast.BranchStmt, inSwitch bool) []ast.Stmt {
		t, ok := l.target[b]
		switch {
		case !ok:
			return nil
		case t.loop == orig && t.tok == token.CONTINUE:
			return []ast.Stmt{&ast.BranchStmt{TokPos: b.TokPos, Tok: token.CONTINUE}}
		case t.loop == orig:
			return []ast.Stmt{brk(b, inSwitch)}
		}
		var out []ast.Stmt
		if x.code != nil {
			out = append(out, assign(x.code, slices.Index(x.to, t)+1, b.TokPos))
		}
		nb := brk(b, inSwitch)
		l.out.leaves[nb] = true
		return append(out, nb)
	})
	for i, t := range x.to {
		if t.tok == token.CONTINUE {
			l.out.measured[t.loop] = true
		}
		b := &ast.BranchStmt{TokPos: end, Tok: t.tok}
		l.target[b] = t
		if x.code == nil || i == len(x.to)-1 && !ends {
			post = append(post, b)
			break
		}
		post = append(post, when(x.code, i+1, []ast.Stmt{b}, end, end))
	}
	if len(x.to) > 0 {
		l.out.exits[s] = x
	}
	if label != "" {
		s = &ast.LabeledStmt{Label: &ast.Ident{NamePos: pos, Name: label}, Colon: pos, Stmt: s}
	}
	return append(append(pre, s), post...)
}

// list rewrites the statements of a block: the body of loop, of the function
// (top), or of another statement.
func (l *jumpLowerer) list(list []ast.Stmt, loop ast.Stmt, top bool) []ast.Stmt {
	// A label before a label is a label before an empty statement.
	var flat []ast.Stmt
	for _, s := range list {
		for {
			a, ok := s.(*ast.LabeledStmt)
			if !ok {
				break
			}
			b, ok := a.Stmt.(*ast.LabeledStmt)
			if !ok {
				break
			}
			if l.goal[a] {
				l.fail("two labels before one statement")
			}
			s = b
		}
		flat = append(flat, s)
	}
	list = flat

	labels := map[*ast.LabeledStmt]int{} // the places of the labels that a goto names
	groups := make([][]ast.Stmt, len(list))
	for i, s := range list {
		if a, ok := s.(*ast.LabeledStmt); ok && l.goal[a] {
			labels[a] = i
		}
		groups[i] = l.stmt(s)
	}
	if len(labels) == 0 {
		return slices.Concat(groups...)
	}
	// The first label that the code jumps back to.
	start := len(list)
	for i := range groups {
		eachBranch(groups[i], false, func(b *ast.BranchStmt, _ bool) []ast.Stmt {
			if p, ok := labels[l.target[b].label]; ok && p <= i {
				start = min(start, p)
			}
			return nil
		})
	}
	sk := &jumpSkip{l: l, code: map[*ast.LabeledStmt]int{}}
	var tail []ast.Stmt
	if start < len(list) {
		tail = l.region(list, groups, labels, start, loop, top, sk)
		list, groups = list[:start], groups[:start]
	}
	for _, s := range list {
		if a, ok := s.(*ast.LabeledStmt); ok && l.goal[a] {
			sk.code[a] = len(sk.code) + 1
		}
	}
	return sk.list(list, groups, tail)
}

// region makes the loop from the label at start to the end of the list.
func (l *jumpLowerer) region(list []ast.Stmt, groups [][]ast.Stmt, labels map[*ast.LabeledStmt]int, start int, loop ast.Stmt, top bool, sk *jumpSkip) []ast.Stmt {
	if loop == nil && !top && l.comesOut(slices.Concat(groups[start:]...)) {
		l.fail("the code jumps back to the label %s in an inner block, and can go on after that block", list[start].(*ast.LabeledStmt).Label.Name)
		return nil
	}
	pos, end := list[start].Pos(), list[len(list)-1].End()
	reg := &jumpRegion{}
	num := map[*ast.LabeledStmt]int{}
	var from []int
	for i, s := range list[start:] {
		if a, ok := s.(*ast.LabeledStmt); ok && l.goal[a] {
			reg.labels = append(reg.labels, a)
			num[a] = len(reg.labels)
			l.out.inRegion[a] = true
			from = append(from, start+i)
		}
	}
	d := &ast.ForStmt{For: pos, Body: &ast.BlockStmt{Lbrace: pos, Rbrace: end}}
	if len(reg.labels) > 1 {
		reg.at = l.name("label", pos)
	}
	l.out.orig[d] = d
	l.out.regions[d] = reg
	// again goes on at the label n.
	again := func(n int, at token.Pos) []ast.Stmt {
		var out []ast.Stmt
		if reg.at != nil {
			out = append(out, assign(reg.at, n, at))
		}
		b := &ast.BranchStmt{TokPos: at, Tok: token.CONTINUE}
		l.target[b] = jumpTarget{tok: token.CONTINUE, loop: d}
		return append(out, b)
	}
	for k, a := range reg.labels {
		to, next := len(list), end
		if k+1 < len(from) {
			to = from[k+1]
			next = list[to].Pos()
			l.declared(list[from[k]:to], list[to:], a, reg.labels[k+1])
		}
		part := slices.Concat(groups[from[k]:to]...)
		// A goto from an inner loop is after that loop now.
		part = eachBranch(part, false, func(b *ast.BranchStmt, _ bool) []ast.Stmt {
			if n, ok := num[l.target[b].label]; ok {
				if l.target[b].tok == token.GOTO && b.Label == nil {
					l.out.measured[d] = true
				}
				return again(n, b.TokPos)
			}
			return nil
		})
		if falls(part) {
			switch {
			case k+1 < len(from):
				part = append(part, again(k+2, next)...)
			case loop != nil:
				b := &ast.BranchStmt{TokPos: end, Tok: token.CONTINUE}
				l.target[b] = jumpTarget{tok: token.CONTINUE, loop: loop}
				part = append(part, b)
			case l.fd.Type.Results.NumFields() == 0:
				part = append(part, &ast.ReturnStmt{Return: end})
			default:
				// Go knows that the code does not come here.
				part = append(part, &ast.ExprStmt{X: &ast.CallExpr{Fun: &ast.Ident{NamePos: end, Name: "panic"}, Lparen: end,
					Args: []ast.Expr{&ast.BasicLit{ValuePos: end, Kind: token.STRING, Value: `"unreachable"`}}, Rparen: end}})
			}
		}
		if k+1 < len(from) {
			part = []ast.Stmt{when(reg.at, k+1, part, list[from[k]].Pos(), next-1)}
		}
		d.Body.List = append(d.Body.List, part...)
	}
	// A goto from before the region goes into it at its label.
	sk.at, sk.num = reg.at, num
	return l.leave(d, d, d.Body)
}

// declared checks that no statement after the label next uses a variable that
// is declared between the label a and next: the two parts are two blocks of
// the loop.
func (l *jumpLowerer) declared(part, after []ast.Stmt, a, next *ast.LabeledStmt) {
	decls := map[types.Object]bool{}
	add := func(id *ast.Ident) {
		if o := l.info.Defs[id]; o != nil {
			decls[o] = true
		}
	}
	for _, s := range part {
		for {
			ls, ok := s.(*ast.LabeledStmt)
			if !ok {
				break
			}
			s = ls.Stmt
		}
		switch s := s.(type) {
		case *ast.AssignStmt:
			for _, e := range s.Lhs {
				if id, ok := e.(*ast.Ident); ok && s.Tok == token.DEFINE {
					add(id)
				}
			}
		case *ast.DeclStmt:
			for _, sp := range s.Decl.(*ast.GenDecl).Specs {
				switch sp := sp.(type) {
				case *ast.ValueSpec:
					for _, id := range sp.Names {
						add(id)
					}
				case *ast.TypeSpec:
					add(sp.Name)
				}
			}
		}
	}
	for _, s := range after {
		ast.Inspect(s, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok && decls[l.info.Uses[id]] {
				l.fail("%s is declared after the label %s and used after the label %s; declare it before the first label", id.Name, a.Label.Name, next.Label.Name)
			}
			return true
		})
	}
}

// jumpSkip rewrites the jumps of a list to a later label of it.
type jumpSkip struct {
	l    *jumpLowerer
	code map[*ast.LabeledStmt]int // the codes of the labels of the list
	// The labels in the region at the end of the list, and its variable.
	at  *ast.Ident
	num map[*ast.LabeledStmt]int

	v    *ast.Ident // the variable skip
	used bool       // a statement reads skip
	sets []*ast.BlockStmt
	wait map[int]bool // the codes that skip can have now
}

func (k *jumpSkip) list(list []ast.Stmt, groups [][]ast.Stmt, tail []ast.Stmt) []ast.Stmt {
	k.wait = map[int]bool{}
	first, last := len(list), -1 // the statements with such a jump
	for i := range groups {
		eachBranch(groups[i], false, func(b *ast.BranchStmt, _ bool) []ast.Stmt {
			if t := k.l.target[b].label; t != nil && (k.code[t] != 0 || k.num[t] != 0) {
				first, last = min(first, i), i
			}
			return nil
		})
	}
	var out, run []ast.Stmt
	flush := func() {
		if len(run) > 0 && len(k.wait) > 0 {
			k.used = true
			run = []ast.Stmt{when(k.v, 0, run, run[0].Pos(), run[len(run)-1].End())}
		}
		out = append(out, run...)
		run = nil
	}
	if first < len(list) {
		k.v = k.l.name("skip", list[first].Pos())
	}
	declare := -1
	for i, s := range list {
		if a, ok := s.(*ast.LabeledStmt); ok && k.wait[k.code[a]] {
			flush()
			delete(k.wait, k.code[a])
			if len(k.wait) > 0 {
				k.used = true
				out = append(out, when(k.v, k.code[a], []ast.Stmt{assign(k.v, 0, s.Pos())}, s.Pos(), s.Pos()))
			} else if last >= i {
				b := &ast.BlockStmt{Lbrace: s.Pos(), List: []ast.Stmt{assign(k.v, 0, s.Pos())}, Rbrace: s.Pos()}
				k.sets = append(k.sets, b)
				out = append(out, b)
			}
		}
		if i == first {
			declare = len(out) + len(run)
		}
		g, set := k.jumps(groups[i])
		run = append(run, g...)
		if len(set) > 0 {
			flush()
			for _, c := range set {
				k.wait[c] = true
			}
		}
	}
	flush()
	var pre []ast.Stmt
	if k.v != nil && k.used {
		pre = append(pre, define(k.v, 0))
	}
	if !k.used {
		for _, b := range k.sets {
			b.List = b.List[1:] // Go permits no variable that is only written
		}
	}
	if k.at != nil {
		d := define(k.at, 1)
		if first < len(list) {
			pre = append(pre, d)
		} else {
			tail = append([]ast.Stmt{d}, tail...)
		}
	}
	if len(pre) > 0 {
		out = slices.Insert(out, declare, pre...)
	}
	return append(out, tail...)
}

// jumps rewrites the jumps in the statements, and gives the codes that skip
// can have after them. The rest of each block around a jump runs only if
// there was no jump.
func (k *jumpSkip) jumps(list []ast.Stmt) (out []ast.Stmt, set []int) {
	add := func(cs []int) {
		for _, c := range cs {
			if !slices.Contains(set, c) {
				set = append(set, c)
			}
		}
	}
	for i, s := range list {
		var in []int
		inner := func(b *[]ast.Stmt) {
			l, cs := k.jumps(*b)
			*b = l
			in = append(in, cs...)
		}
		switch s := s.(type) {
		case *ast.BranchStmt:
			a := k.l.target[s].label
			c := k.code[a]
			if a == nil || c == 0 && k.num[a] == 0 {
				break
			}
			b := &ast.BlockStmt{Lbrace: s.TokPos, Rbrace: s.TokPos}
			if n := k.num[a]; n != 0 {
				c = -1 // the region is after all the other labels
				if n > 1 {
					b.List = append(b.List, assign(k.at, n, s.TokPos))
				}
			}
			b.List = append([]ast.Stmt{assign(k.v, c, s.TokPos)}, b.List...)
			k.sets = append(k.sets, b)
			add([]int{c})
			return append(out, b), set
		case *ast.BlockStmt:
			inner(&s.List)
		case *ast.IfStmt:
			inner(&s.Body.List)
			if s.Else != nil {
				_, cs := k.jumps([]ast.Stmt{s.Else})
				in = append(in, cs...)
			}
		case *ast.SwitchStmt:
			k.clauses(s.Body, inner)
		case *ast.TypeSwitchStmt:
			k.clauses(s.Body, inner)
		case *ast.SelectStmt:
			k.clauses(s.Body, inner)
		}
		out = append(out, s)
		if len(in) == 0 {
			continue
		}
		add(in)
		if rest := list[i+1:]; len(rest) > 0 {
			pos, end := rest[0].Pos(), rest[len(rest)-1].End()
			r, cs := k.jumps(rest)
			add(cs)
			k.used = true
			out = append(out, when(k.v, 0, r, pos, end))
		}
		return out, set
	}
	return out, set
}

func (k *jumpSkip) clauses(body *ast.BlockStmt, inner func(*[]ast.Stmt)) {
	for _, c := range body.List {
		switch c := c.(type) {
		case *ast.CaseClause:
			inner(&c.Body)
		case *ast.CommClause:
			inner(&c.Body)
		}
	}
}

// name gives a new variable at pos. It hides no name of the package, which a
// contract can use.
func (l *jumpLowerer) name(base string, pos token.Pos) *ast.Ident {
	n := base
	for i := 1; l.names[n] || l.pkg.Scope().Lookup(n) != nil; i++ {
		n = base + strconv.Itoa(i)
	}
	l.names[n] = true
	return &ast.Ident{NamePos: pos, Name: n}
}

func intLit(n int, pos token.Pos) ast.Expr {
	if n < 0 {
		return &ast.UnaryExpr{OpPos: pos, Op: token.SUB, X: intLit(-n, pos)}
	}
	return &ast.BasicLit{ValuePos: pos, Kind: token.INT, Value: strconv.Itoa(n)}
}

func define(v *ast.Ident, n int) ast.Stmt {
	return &ast.AssignStmt{Lhs: []ast.Expr{v}, TokPos: v.NamePos, Tok: token.DEFINE, Rhs: []ast.Expr{intLit(n, v.NamePos)}}
}

func assign(v *ast.Ident, n int, pos token.Pos) ast.Stmt {
	return &ast.AssignStmt{Lhs: []ast.Expr{&ast.Ident{NamePos: pos, Name: v.Name}}, TokPos: pos, Tok: token.ASSIGN, Rhs: []ast.Expr{intLit(n, pos)}}
}

// when makes if v == n { list }, from pos to end.
func when(v *ast.Ident, n int, list []ast.Stmt, pos, end token.Pos) ast.Stmt {
	cond := &ast.BinaryExpr{X: &ast.Ident{NamePos: pos, Name: v.Name}, OpPos: pos, Op: token.EQL, Y: intLit(n, pos)}
	return &ast.IfStmt{If: pos, Cond: cond, Body: &ast.BlockStmt{Lbrace: pos, List: list, Rbrace: end}}
}

// falls tells if the code can come to the end of the list. It is false only
// if Go cannot come there.
func falls(list []ast.Stmt) bool {
	if len(list) == 0 {
		return true
	}
	clauses := func(body *ast.BlockStmt) bool {
		def, end := false, false
		for _, c := range body.List {
			cc, ok := c.(*ast.CaseClause)
			if !ok {
				return true
			}
			def = def || cc.List == nil
			end = end || falls(cc.Body)
		}
		eachClause(body, func(b *ast.BranchStmt, _ bool) []ast.Stmt {
			end = end || b.Tok != token.CONTINUE
			return nil
		})
		return !def || end
	}
	switch s := list[len(list)-1].(type) {
	case *ast.ReturnStmt:
		return false
	case *ast.BranchStmt:
		return s.Tok == token.FALLTHROUGH
	case *ast.ExprStmt, *ast.LabeledStmt:
		return true
	case *ast.BlockStmt:
		return falls(s.List)
	case *ast.IfStmt:
		return s.Else == nil || falls(s.Body.List) || falls([]ast.Stmt{s.Else})
	case *ast.SwitchStmt:
		return clauses(s.Body)
	case *ast.TypeSwitchStmt:
		return clauses(s.Body)
	}
	return true
}

// comesOut tells if the code can go on after the block that ends with the
// list: at the end of the list, or by a break of the switch that has the block
// as a case. That break would leave the loop that the labels make.
func (l *jumpLowerer) comesOut(list []ast.Stmt) bool {
	out := falls(list)
	eachBranch(list, false, func(b *ast.BranchStmt, inSwitch bool) []ast.Stmt {
		_, ok := l.target[b]
		out = out || b.Tok == token.BREAK && !ok && !inSwitch
		return nil
	})
	return out
}

// loopFacts are the contracts of a loop that is translated now, for the jumps
// to it from the loops in it.
type loopFacts struct {
	invs  []string // the invariants of the user
	dec   string   // the measure, or "" if a range loop has its own
	start string   // the variable that has the measure at the start of the body
	post  ast.Stmt
}

// leavesOrTarget tells if a jump leaves the loop s for another place than its
// end, or goes from an inner loop to s.
func (j *jumpInfo) leavesOrTarget(s ast.Stmt) bool {
	if j.exits[s] != nil || j.regions[s] != nil {
		return true
	}
	o := s
	if c := j.orig[s]; c != nil {
		o = c
	}
	for _, x := range j.exits {
		if slices.ContainsFunc(x.to, func(t jumpTarget) bool { return t.loop == o }) {
			return true
		}
	}
	return false
}

// enterLoop records the contracts of a loop.
func (f *funcCtx) enterLoop(s ast.Stmt, invs []string, dec string, post ast.Stmt) *loopFacts {
	j := f.t.jumps
	o := s
	if c := j.orig[s]; c != nil {
		o = c
	}
	lf := &loopFacts{invs: invs, dec: dec, post: post}
	if f.loopFacts == nil {
		f.loopFacts = map[ast.Stmt]*loopFacts{}
	}
	f.loopFacts[o] = lf
	if dec != "" && j.measured[o] {
		if strings.Contains(dec, "_h") {
			f.t.unsupported(s, "a jump from an inner loop to a loop whose measure reads the heap")
		}
		lf.start = f.tmp("start")
	}
	return lf
}

// saveMeasure writes the line at the start of the body that saves the measure.
func (f *funcCtx) saveMeasure(lf *loopFacts, ind int) {
	if lf.start != "" {
		f.line(ind, fmt.Sprintf("let %s := %s", lf.start, lf.dec))
	}
}

// labelsWhy names the labels of a function that lowerJumps did not rewrite.
func (f *funcCtx) labelsWhy() string {
	why := f.t.jumps.why[f.fd]
	if f.lit != nil {
		why = "in a function literal"
	}
	if why == "" {
		return "labels"
	}
	return "labels (" + why + ")"
}

// loopLabel gives the node that has the contract comments of a loop directly
// before it: the loop, or its label.
func (t *translator) loopLabel(s ast.Node) ast.Node {
	if st, ok := s.(ast.Stmt); ok && t.commentBefore(s) == nil {
		if a := t.jumps.label[t.jumps.orig[st]]; a != nil {
			return a
		}
	}
	return s
}

// regionContracts gives the invariants and the measure of the loop s that
// lowerJumps made for labels: each label has its own.
func (f *funcCtx) regionContracts(s *ast.ForStmt, reg *jumpRegion) (invs []string, dec string) {
	at := ""
	if reg.at != nil {
		at = f.names[f.t.info.Defs[reg.at]]
	}
	var is, decs, codes []string
	for k, a := range reg.labels {
		li, ld := f.loopContracts(a, a.Pos(), false)
		cond := "¬ done"
		if at != "" {
			c := fmt.Sprintf("%s = %d", at, k+1)
			codes = append(codes, c)
			cond += " → " + c
		}
		if len(li) > 0 {
			is = append(is, fmt.Sprintf("(%s → %s)", cond, atom(conj(li))))
		}
		decs = append(decs, ld)
		f.setLabel(a, &labelFacts{invs: li, loop: s, k: k})
	}
	if at == "" {
		return is, decs[0]
	}
	// The code can come to a later label with no goto, and the measure must
	// be smaller there too: n * measure + (the labels after it).
	n := len(decs)
	dec = labelMeasure(decs[n-1], n, n-1)
	for k := n - 2; k >= 0; k-- {
		dec = fmt.Sprintf("(if %s then %s else %s)", codes[k], labelMeasure(decs[k], n, k), dec)
	}
	for k, a := range reg.labels {
		f.labels[a].dec = labelMeasure(decs[k], n, k)
	}
	return append(is, fmt.Sprintf("(¬ done → %s)", strings.Join(codes, " ∨ "))), dec
}

func labelMeasure(dec string, n, k int) string {
	if k == n-1 {
		return fmt.Sprintf("%d * %s", n, dec)
	}
	return fmt.Sprintf("%d * %s + %d", n, dec, n-1-k)
}

// labelFacts are the contracts of a label in a loop that lowerJumps made.
type labelFacts struct {
	invs []string
	dec  string
	loop ast.Stmt
	k    int
}

func (f *funcCtx) setLabel(a *ast.LabeledStmt, lf *labelFacts) {
	if f.labels == nil {
		f.labels = map[*ast.LabeledStmt]*labelFacts{}
	}
	f.labels[a] = lf
}

// jumpInvariants adds to the invariants of a loop what is true after a jump
// out of it. The invariants of the user hold only until the jump. After it,
// the invariants at the target hold, and the measure of the loop to go on
// with is smaller than at the start of its body. cond is the condition of the
// loop, or "" if an invariant cannot repeat it.
func (f *funcCtx) jumpInvariants(s ast.Stmt, invs []string, body *ast.BlockStmt, cond string) []string {
	x := f.t.jumps.exits[s]
	if x == nil {
		return invs
	}
	ret := "" // a return ends the loop too
	if f.retVar != "" && hasReturn(body) {
		ret = fmt.Sprintf("%s = none → ", f.retVar)
	}
	region := f.t.jumps.regions[s] != nil
	code := ""
	if x.code != nil {
		code = f.names[f.t.info.Defs[x.code]]
	}
	if len(invs) > 0 && !region {
		until := "¬ done"
		if code != "" {
			until = code + " = 0"
		}
		invs = []string{fmt.Sprintf("(%s → %s)", until, atom(conj(invs)))}
	}
	if code != "" {
		codes := []string{code + " = 0"}
		for i := range x.to {
			codes = append(codes, fmt.Sprintf("%s = %d", code, i+1))
		}
		invs = append(invs, fmt.Sprintf("(¬ done → %s = 0)", code), "("+strings.Join(codes, " ∨ ")+")")
		if cond != "" && !f.hasOwnBreak(body) {
			invs = append(invs, fmt.Sprintf("(done → %s%s = 0 → ¬ %s)", ret, code, atom(cond)))
		}
	}
	for i, t := range x.to {
		parts := f.atTarget(s, t)
		if len(parts) == 0 {
			continue
		}
		if code != "" {
			invs = append(invs, fmt.Sprintf("(%s = %d → %s)", code, i+1, atom(conj(parts))))
		} else {
			invs = append(invs, fmt.Sprintf("(done → %s%s)", ret, atom(conj(parts))))
		}
	}
	return invs
}

// hasOwnBreak tells if a loop body has a break of that loop in the source.
func (f *funcCtx) hasOwnBreak(body *ast.BlockStmt) bool {
	found := false
	eachBranch(body.List, false, func(b *ast.BranchStmt, inSwitch bool) []ast.Stmt {
		found = found || b.Tok == token.BREAK && !f.t.jumps.leaves[b] && (!inSwitch || b.Label != nil)
		return nil
	})
	return found
}

// atTarget gives the conditions that must hold when a jump out of the loop s
// comes to its target t.
func (f *funcCtx) atTarget(s ast.Stmt, t jumpTarget) []string {
	if t.tok == token.GOTO {
		if lf := f.labels[t.label]; lf != nil {
			loop, dec := f.loopFacts[lf.loop], lf.dec
			if dec == "" {
				dec = loop.dec
			}
			parts := slices.Clone(lf.invs)
			if loop.start != "" {
				parts = append(parts, fmt.Sprintf("(%s < %s)", dec, loop.start))
			}
			return parts
		}
		// A label that the code only jumps forward to.
		ind := f.loopInd
		f.loopInd = -1
		defer func() { f.loopInd = ind }()
		return f.labelInvariants(t.label)
	}
	lf := f.loopFacts[t.loop]
	if lf == nil {
		return nil
	}
	parts := slices.Clone(lf.invs)
	if t.tok == token.CONTINUE {
		if lf.start != "" {
			parts = append(parts, fmt.Sprintf("(%s < %s)", lf.dec, lf.start))
		}
		parts = f.afterPost(s, parts, lf.post)
	}
	return parts
}

// labelInvariants reads the invariants of a label that starts no loop.
func (f *funcCtx) labelInvariants(a *ast.LabeledStmt) (invs []string) {
	for _, d := range f.t.directives(f.t.commentBefore(a)) {
		if d.kind != "invariant" {
			if !f.t.jumps.inRegion[a] {
				f.t.errorf(d.pos, "//lean:%s is not permitted on a label that the code only jumps forward to; use invariant", d.kind)
			}
			continue
		}
		invs = append(invs, f.specExpr(d, a.Pos(), nil, false))
	}
	return invs
}

// afterPost gives the conditions that hold before the post statement if parts
// hold after it: a continue of an outer loop runs its post statement after
// the inner loop.
func (f *funcCtx) afterPost(at ast.Stmt, parts []string, post ast.Stmt) []string {
	if post == nil || len(parts) == 0 {
		return parts
	}
	var lhs, vals []string
	target := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		if !ok {
			return false
		}
		n, ok := f.names[f.t.info.Uses[id]]
		lhs = append(lhs, n)
		return ok
	}
	ok := true
	f.pure = true
	switch p := post.(type) {
	case *ast.IncDecStmt:
		op := token.ADD
		if p.Tok == token.DEC {
			op = token.SUB
		}
		ok = target(p.X)
		if ok {
			vals = append(vals, f.binop(op, p.X, &ast.BasicLit{Kind: token.INT, Value: "1"}, f.t.info.Types[p.X].Type, p))
		}
	case *ast.AssignStmt:
		ok = len(p.Lhs) == len(p.Rhs)
		for i := 0; ok && i < len(p.Lhs); i++ {
			ok = target(p.Lhs[i]) && !hasCall(f.t.info, p.Rhs[i])
			if !ok {
				break
			}
			if p.Tok == token.ASSIGN {
				vals = append(vals, f.valueAs(p.Rhs[i], f.t.info.Types[p.Lhs[i]].Type))
			} else {
				vals = append(vals, f.binop(assignOp(p.Tok), p.Lhs[i], p.Rhs[i], f.t.info.Types[p.Lhs[i]].Type, p))
			}
		}
	default:
		ok = false
	}
	f.pure = false
	for _, v := range vals {
		ok = ok && !strings.Contains(v, "←")
	}
	if !ok {
		f.t.unsupported(at, "a jump out of an inner loop to a loop whose post statement is not an assignment of variables without a call")
		return parts
	}
	var alts []string
	to := map[string]string{}
	for i, n := range lhs {
		alts = append(alts, regexp.QuoteMeta(n))
		to[n] = atom(strip(vals[i]))
	}
	word := regexp.MustCompile(`[\p{L}\p{N}_.'!?«»]+`)
	name := regexp.MustCompile(`^(` + strings.Join(alts, "|") + `)(\..*)?$`)
	out := make([]string, len(parts))
	for i, p := range parts {
		out[i] = word.ReplaceAllStringFunc(p, func(w string) string {
			if m := name.FindStringSubmatch(w); m != nil {
				return to[m[1]] + m[2]
			}
			return w
		})
	}
	return out
}

// isJump tells if a statement is a break or a continue: no code runs after it.
func isJump(s ast.Stmt) bool {
	b, ok := s.(*ast.BranchStmt)
	return ok && (b.Tok == token.BREAK || b.Tok == token.CONTINUE)
}
