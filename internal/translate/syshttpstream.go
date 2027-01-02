package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
)

// The event stream of a handler (#928). Each request makes a channel and puts
// it in a sync.Map, and one goroutine of the program sends each event on all of
// them, with a default:
//
//	streams.Range(func(key, value any) bool {
//		select {
//		case value.(chan T) <- e:
//		default:
//		}
//		return true
//	})
//
// The program can use the map in no other way, so it cannot see how many
// requests there are, or what they got: a send never waits. One request that
// looks at one event stands for all of them, as for the reads of a handler
// (syshttpreads.go). So the model of the map is one channel with no buffer. The
// goroutine of the reads waits there from the start of the server on. The
// program gives it an event, or goes on. A request of Go can take the event later
// than the send, and it then reads later: the goroutine has the event earlier,
// and can wait as long before it reads. An event that is a pointer keeps its
// identity on the way: a write of the node after the send is a race with a read
// of the request.
//
// The model can have an event for a request that had no stream yet when the
// program sent it. That can only add a race.

// httpStreamMaps finds the variables streams := &sync.Map{} that the program
// uses only in this way, with the element type of the channels.
func (t *translator) httpStreamMaps(order []*ast.FuncDecl) {
	handlers := []*ast.FuncLit{}
	for _, s := range t.sysHTTP.all {
		handlers = append(handlers, s.handlers...)
	}
	inHandler := func(n ast.Node) bool {
		for _, h := range handlers {
			if within(h, n.Pos()) {
				return true
			}
		}
		return false
	}
	for _, fd := range order {
		if t.sysLitOf[fd] != nil {
			continue // a literal is in the body of its function
		}
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			st, ok := n.(ast.Stmt)
			if !ok {
				return true
			}
			obj, rhs := t.httpDecl(st)
			u, ok := rhs.(*ast.UnaryExpr)
			if obj == nil || !ok || u.Op != token.AND || inHandler(st) {
				return true
			}
			lit, ok := ast.Unparen(u.X).(*ast.CompositeLit)
			if path, name, ptr := sysNamed(obj.Type()); !ok || len(lit.Elts) != 0 || path != "sync" || name != "Map" || !ptr {
				return true
			}
			allowed := map[*ast.Ident]bool{}
			var ranges []*ast.ExprStmt
			var elem types.Type
			same := true
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				switch n := n.(type) {
				case *ast.ExprStmt:
					if id, ty := t.httpBroadcast(n, obj); id != nil && !inHandler(n) {
						allowed[id] = true
						ranges = append(ranges, n)
						same = same && (elem == nil || types.Identical(elem, ty))
						elem = ty
					}
				case *ast.CallExpr:
					if id, name := t.httpMapCall(n, obj); id != nil && inHandler(n) && (name == "Store" || name == "Delete") {
						allowed[id] = true
						if name == "Store" && len(n.Args) == 2 {
							// Another type would panic in the assertion.
							ch, ok := t.info.TypeOf(n.Args[1]).(*types.Chan)
							if !ok || ch.Dir() != types.SendRecv {
								same = false
								break
							}
							same = same && (elem == nil || types.Identical(elem, ch.Elem()))
							elem = ch.Elem()
						}
					}
				}
				return true
			})
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				if id, ok := n.(*ast.Ident); ok && t.info.Uses[id] == obj && !allowed[id] {
					same = false
				}
				return true
			})
			if !same || elem == nil {
				return true // local reports the variable
			}
			t.sysHTTP.streams[obj] = elem
			t.sysHTTP.streamStmts[st] = obj
			for _, r := range ranges {
				t.sysHTTP.streamStmts[r] = obj
			}
			return true
		})
	}
}

// httpMapCall gives the name of m and of the method of a call m.M(…).
func (t *translator) httpMapCall(c *ast.CallExpr, m types.Object) (*ast.Ident, string) {
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return nil, ""
	}
	id, ok := ast.Unparen(sel.X).(*ast.Ident)
	if !ok || t.info.Uses[id] != m {
		return nil, ""
	}
	return id, sel.Sel.Name
}

// httpBroadcast matches the statement above, for the map m. It gives the name m
// in it, and T.
func (t *translator) httpBroadcast(st *ast.ExprStmt, m types.Object) (*ast.Ident, types.Type) {
	c, ok := ast.Unparen(st.X).(*ast.CallExpr)
	if !ok {
		return nil, nil
	}
	id, name := t.httpMapCall(c, m)
	if id == nil || name != "Range" || len(c.Args) != 1 {
		return nil, nil
	}
	lit, ok := ast.Unparen(c.Args[0]).(*ast.FuncLit)
	if !ok || len(lit.Body.List) != 2 {
		return nil, nil
	}
	send := httpSend(lit)
	ret, ok := lit.Body.List[1].(*ast.ReturnStmt)
	if !ok || send == nil || len(ret.Results) != 1 {
		return nil, nil
	}
	if v := t.info.Types[ret.Results[0]].Value; v == nil || v.String() != "true" {
		return nil, nil
	}
	as, ok := ast.Unparen(send.Chan).(*ast.TypeAssertExpr)
	if !ok || as.Type == nil {
		return nil, nil
	}
	ch, ok := t.info.TypeOf(as.Type).(*types.Chan)
	params := t.info.TypeOf(lit).(*types.Signature).Params()
	value, _ := ast.Unparen(as.X).(*ast.Ident)
	// The stored value is a chan T, so an assertion to chan<- T would panic.
	if !ok || ch.Dir() != types.SendRecv || value == nil || t.info.Uses[value] != params.At(1) {
		return nil, nil
	}
	// The event is one of the program, and not of the request. Go evaluates it
	// for each request, also for one that takes the default:, and the model at
	// most once: so it has no effects.
	pure := true
	ast.Inspect(send.Value, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.Ident:
			pure = pure && t.info.Uses[n] != params.At(0) && t.info.Uses[n] != params.At(1)
		case *ast.CallExpr, *ast.FuncLit:
			pure = false
		case *ast.UnaryExpr:
			pure = pure && n.Op != token.ARROW
		}
		return true
	})
	if !pure || !types.Identical(t.info.TypeOf(send.Value), ch.Elem()) || !httpEvent(ch.Elem()) {
		return nil, nil
	}
	return id, ch.Elem()
}

// httpSend gives the send of a select { case ch <- e: default: } that starts
// the body of lit, with no statements in its cases.
func httpSend(lit *ast.FuncLit) *ast.SendStmt {
	sel, ok := lit.Body.List[0].(*ast.SelectStmt)
	if !ok || len(sel.Body.List) != 2 {
		return nil
	}
	var send *ast.SendStmt
	dflt := false
	for _, cl := range sel.Body.List {
		cc := cl.(*ast.CommClause)
		if len(cc.Body) != 0 {
			return nil
		}
		if cc.Comm == nil {
			dflt = true
		} else if s, ok := cc.Comm.(*ast.SendStmt); ok {
			send = s
		}
	}
	if !dflt {
		return nil
	}
	return send
}

// httpEvent says that a stream can have events of the type: a pointer to a
// struct, or a string, a number or a boolean with no type name.
func httpEvent(ty types.Type) bool {
	b, ok := types.Unalias(ty).(*types.Basic)
	return sysPtr(ty) || ok && b.Info()&(types.IsString|types.IsInteger|types.IsBoolean) != 0
}

// streamStmt translates the declaration of a map of streams and its Range.
func (sf *sysFunc) streamStmt(st ast.Stmt, m types.Object) {
	rng, ok := st.(*ast.ExprStmt)
	if !ok {
		sf.emit(st, fmt.Sprintf(".makeChan %d 0", sf.local(m)))
		return
	}
	lit := ast.Unparen(ast.Unparen(rng.X).(*ast.CallExpr).Args[0]).(*ast.FuncLit)
	e := httpSend(lit).Value
	end := sf.newLabel()
	sf.either(st, end) // no request, or only others
	v := ""
	if sysPtr(sf.t.sysHTTP.streams[m]) {
		v = sf.pack(e, sf.t.sysHTTP.streams[m])
	} else {
		v = sf.expr(e)
	}
	sf.fixups = append(sf.fixups, fixup{at: sf.emit(st, ""), render: func(target func(int) int) string {
		return fmt.Sprintf(".select [.send (.var %d) %s %d] (some %d)", sf.local(m), v, target(end), target(end))
	}})
	sf.setLabel(end)
}

// httpStream is a channel that a handler makes for its events.
type httpStream struct {
	elem  types.Type
	seeds []ast.Expr     // the maps whose nodes the handler sends on it
	maps  []types.Object // the maps that it is in
}

// findStreams finds the channels that the handler makes, and what is in them.
func (h *httpHandlerReads) findStreams() {
	h.streams = map[types.Object]*httpStream{}
	ast.Inspect(h.lit.Body, func(n ast.Node) bool {
		if st, ok := n.(ast.Stmt); ok {
			if x, ch := h.makeStream(st); x != nil {
				h.streams[x] = &httpStream{elem: ch.Elem()}
			}
		}
		return true
	})
	ast.Inspect(h.lit.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.RangeStmt:
			if s := h.seed(n); s != nil {
				s.seeds = append(s.seeds, n.X)
			}
		case *ast.ExprStmt:
			if m, s := h.store(n); s != nil {
				s.maps = append(s.maps, m)
			}
		}
		return true
	})
}

// makeStream matches x := make(chan T, n) with a constant n.
func (h *httpHandlerReads) makeStream(st ast.Stmt) (types.Object, *types.Chan) {
	x, e := h.t.httpDecl(st)
	c, ok := e.(*ast.CallExpr)
	if x == nil || !ok || len(c.Args) == 0 || len(c.Args) == 2 && h.t.info.Types[c.Args[1]].Value == nil {
		return nil, nil
	}
	id, ok := ast.Unparen(c.Fun).(*ast.Ident)
	if !ok {
		return nil, nil
	}
	if b, ok := h.t.info.Uses[id].(*types.Builtin); !ok || b.Name() != "make" {
		return nil, nil
	}
	ch, ok := x.Type().(*types.Chan)
	if !ok || ch.Dir() != types.SendRecv || !httpEvent(ch.Elem()) {
		return nil, nil
	}
	return x, ch
}

func (h *httpHandlerReads) stream(e ast.Expr) *httpStream {
	id, _ := ast.Unparen(e).(*ast.Ident)
	return h.streams[h.t.info.Uses[id]]
}

// seed matches for _, n := range m { stream <- n } for a captured map m of
// nodes. It can wait for ever, as no other goroutine takes from the stream.
func (h *httpHandlerReads) seed(s *ast.RangeStmt) *httpStream {
	key, _ := s.Key.(*ast.Ident)
	n, _ := s.Value.(*ast.Ident)
	if s.Tok != token.DEFINE || key == nil || key.Name != "_" || n == nil || n.Name == "_" || len(s.Body.List) != 1 ||
		!sysMapPtr(h.t.info.TypeOf(s.X)) || !h.captured(h.root(s.X)) {
		return nil
	}
	send, ok := s.Body.List[0].(*ast.SendStmt)
	if !ok {
		return nil
	}
	v, ok := ast.Unparen(send.Value).(*ast.Ident)
	if !ok || h.t.info.Uses[v] != h.t.info.Defs[n] {
		return nil
	}
	return h.stream(send.Chan)
}

// store matches m.Store(k, stream) for a map m of streams.
func (h *httpHandlerReads) store(s *ast.ExprStmt) (types.Object, *httpStream) {
	c, ok := ast.Unparen(s.X).(*ast.CallExpr)
	if !ok || len(c.Args) != 2 {
		return nil, nil
	}
	for m := range h.t.sysHTTP.streams {
		if id, name := h.t.httpMapCall(c, m); id != nil && name == "Store" {
			return m, h.stream(c.Args[1])
		}
	}
	return nil, nil
}

// event matches e := <-stream, and gives e.
func (h *httpHandlerReads) event(st ast.Stmt) (types.Object, *httpStream) {
	x, rhs := h.t.httpDecl(st)
	u, ok := rhs.(*ast.UnaryExpr)
	if x == nil || !ok || u.Op != token.ARROW {
		return nil, nil
	}
	return x, h.stream(u.X)
}

// anyEvent gives the variable e of the node that a request takes from its
// stream s: one that it sent itself, or one of the program.
func (sf *sysFunc) anyEvent(e types.Object, s *httpStream, at ast.Node) {
	end := sf.newLabel()
	for i, m := range s.seeds {
		next := sf.newLabel()
		if i < len(s.seeds)-1 || len(s.maps) > 0 {
			sf.either(at, next)
		}
		sf.anyEntry(e, m, at)
		sf.jmp(at, end)
		sf.setLabel(next)
	}
	for i, m := range s.maps {
		next := sf.newLabel()
		if i < len(s.maps)-1 {
			sf.either(at, next)
		}
		v, ok := sf.tmp(), sf.tmp()
		sf.emit(at, fmt.Sprintf(".recv (.var %d) %d %d", sf.local(m), v, ok))
		sf.unpack(sf.local(e), sf.width(e.Type()), fmt.Sprintf("(.var %d)", v), at)
		sf.emit(at, fmt.Sprintf(".assign %d (.lit 0)", v)) // fewer states
		sf.jmp(at, end)
		sf.setLabel(next)
	}
	sf.setLabel(end)
}
