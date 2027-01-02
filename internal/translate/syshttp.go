package translate

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"regexp"
	"strings"
)

// A server of a concurrent program (issue #928). Its mux is fresh, and each
// registration is a statement of the same block, before the server. The
// server has one ListenAndServe and at most one Shutdown, which can be in a
// goroutine. Nothing else gets either pointer. Check these restrictions
// before translating the calls: there is no general model of a Handler.
type sysHTTPProgram struct {
	setup     map[ast.Stmt]*sysHTTPServer
	calls     map[*ast.CallExpr]*sysHTTPServer
	servers   map[types.Object]bool
	addresses map[*ast.SelectorExpr]types.Object
	all       []*sysHTTPServer
	// The goroutine of the reads of a handler, and the set of these
	// (syshttpreads.go).
	requests map[*ast.FuncLit]*ast.FuncLit
	reads    map[*ast.FuncLit][][]*httpRun
	// The maps of streams, with the type of the events, and their statements
	// (syshttpstream.go).
	streams     map[types.Object]types.Type
	streamStmts map[ast.Stmt]types.Object
}

type sysHTTPServer struct {
	obj              types.Object
	init             ast.Stmt
	addr             ast.Expr
	base             *ast.Ident
	handlers         []*ast.FuncLit
	listen, shutdown *ast.CallExpr
}

// A path of literal segments, optionally with one final wildcard. There is
// no escaping, cleaning or trailing slash (except for the root). In this
// set only two identical patterns, or two differing just in the name of
// the wildcard, can conflict. They are rejected also with httpmuxgo121.
var sysHTTPPath = regexp.MustCompile(`^/(?:[a-zA-Z0-9_-]+(?:/[a-zA-Z0-9_-]+)*(?:/\{[a-zA-Z_][a-zA-Z0-9_]*\})?)?$`)

func (t *translator) httpServers(order []*ast.FuncDecl) sysHTTPProgram {
	p := sysHTTPProgram{
		setup: map[ast.Stmt]*sysHTTPServer{}, calls: map[*ast.CallExpr]*sysHTTPServer{},
		servers: map[types.Object]bool{}, addresses: map[*ast.SelectorExpr]types.Object{},
		requests: map[*ast.FuncLit]*ast.FuncLit{}, reads: map[*ast.FuncLit][][]*httpRun{},
		streams: map[types.Object]types.Type{}, streamStmts: map[ast.Stmt]types.Object{},
	}
	for _, fd := range order {
		if fd.Body == nil {
			continue
		}
		for i, st := range fd.Body.List {
			mux, rhs := t.httpDecl(st)
			c, ok := rhs.(*ast.CallExpr)
			if mux == nil || !ok {
				continue
			}
			if fn := t.callee(c); fn == nil || fn.FullName() != "net/http.NewServeMux" {
				continue
			}
			p.checkServer(t, fd.Body, i, mux)
		}
	}
	return p
}

// httpDecl matches a fresh local x := e.
func (t *translator) httpDecl(st ast.Stmt) (types.Object, ast.Expr) {
	if a, ok := st.(*ast.AssignStmt); ok && a.Tok == token.DEFINE && len(a.Lhs) == 1 && len(a.Rhs) == 1 {
		if id, ok := a.Lhs[0].(*ast.Ident); ok && id.Name != "_" {
			return t.info.Defs[id], ast.Unparen(a.Rhs[0])
		}
	}
	return nil, nil
}

func (p *sysHTTPProgram) checkServer(t *translator, body *ast.BlockStmt, start int, mux types.Object) {
	s := &sysHTTPServer{}
	p.setup[body.List[start]] = s
	p.all = append(p.all, s)
	allowed := map[*ast.Ident]bool{}
	paths := map[string]bool{}
	for _, st := range body.List[start+1:] {
		if s.obj == nil {
			if e, ok := st.(*ast.ExprStmt); ok {
				if c, id, method := t.httpMethod(e, mux); method == "HandleFunc" && len(c.Args) == 2 {
					allowed[id] = true
					p.setup[st] = s
					path := t.info.Types[c.Args[0]].Value
					lit, ok := ast.Unparen(c.Args[1]).(*ast.FuncLit)
					if path == nil || !sysHTTPPath.MatchString(constant.StringVal(path)) || !ok {
						t.unsupported(c, "ServeMux.HandleFunc without a simple constant path and a handler literal in a concurrent program")
						continue
					}
					key, _, _ := strings.Cut(constant.StringVal(path), "{")
					if paths[key] {
						t.unsupported(c, "conflicting ServeMux patterns in a concurrent program")
					}
					paths[key] = true
					s.handlers = append(s.handlers, lit)
					continue
				}
			}
			obj, rhs := t.httpDecl(st)
			addr, ok := rhs.(*ast.UnaryExpr)
			if obj == nil || !ok || addr.Op != token.AND {
				continue
			}
			lit, ok := ast.Unparen(addr.X).(*ast.CompositeLit)
			if path, name, ptr := sysNamed(obj.Type()); !ok || path != "net/http" || name != "Server" || !ptr {
				continue
			}
			for _, el := range lit.Elts {
				kv, ok := el.(*ast.KeyValueExpr)
				if !ok || kv.Key.(*ast.Ident).Name != "Handler" {
					continue
				}
				id, ok := ast.Unparen(kv.Value).(*ast.Ident)
				if ok && t.info.Uses[id] == mux {
					allowed[id] = true
					s.obj, s.init = obj, st
					p.setup[st], p.servers[obj] = s, true
					s.fields(t, lit)
				}
			}
			continue
		}
		check := func(call ast.Stmt, inGo bool) {
			c, id, method := t.httpMethod(call, s.obj)
			switch {
			case method == "ListenAndServe" && !inGo && s.listen == nil:
				s.listen = c
			case method == "Shutdown" && s.shutdown == nil:
				s.shutdown = c
			default:
				return
			}
			allowed[id], p.calls[c] = true, s
		}
		check(st, false)
		if g, ok := st.(*ast.GoStmt); ok {
			if lit, ok := ast.Unparen(g.Call.Fun).(*ast.FuncLit); ok {
				for _, child := range lit.Body.List {
					check(child, true)
				}
			}
		}
	}
	if s.listen == nil {
		t.unsupported(body.List[start], "a new ServeMux without a local http.Server{Handler: mux} and one direct ListenAndServe in a concurrent program")
	}
	// Mark selectors that cannot be reads, before their children are visited.
	writes := map[*ast.SelectorExpr]bool{}
	mark := func(e ast.Expr) {
		if sel, ok := ast.Unparen(e).(*ast.SelectorExpr); ok {
			writes[sel] = true
		}
	}
	ast.Inspect(body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.AssignStmt:
			for _, lhs := range x.Lhs {
				mark(lhs)
			}
		case *ast.RangeStmt:
			mark(x.Key)
			mark(x.Value)
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				mark(x.X)
			}
		case *ast.SelectorExpr:
			id, ok := ast.Unparen(x.X).(*ast.Ident)
			if !ok || s.obj == nil || t.info.Uses[id] != s.obj || x.Sel.Name != "Addr" {
				return true
			}
			if writes[x] {
				t.unsupported(x, "writing or taking the address of read-only http.Server.Addr in a concurrent program")
				allowed[id] = true
				return true
			}
			allowed[id], p.addresses[x] = true, s.obj
		}
		if id, ok := n.(*ast.Ident); ok && !allowed[id] {
			if obj := t.info.Uses[id]; obj != nil && (obj == mux || obj == s.obj) {
				t.unsupported(id, "this use of "+id.Name+" (only direct local HTTP registrations, one ListenAndServe and at most one Shutdown in a concurrent program)")
			}
		}
		return true
	})
}

// httpMethod matches a call on the exact local, alone or assigned to a
// variable (also in an if initializer). No subexpression or loop can make
// the call run more than once, or leave its order unspecified.
func (t *translator) httpMethod(st ast.Stmt, recv types.Object) (*ast.CallExpr, *ast.Ident, string) {
	if i, ok := st.(*ast.IfStmt); ok {
		st = i.Init
	}
	var e ast.Expr
	switch a := st.(type) {
	case *ast.ExprStmt:
		e = a.X
	case *ast.AssignStmt:
		if len(a.Lhs) == 1 && len(a.Rhs) == 1 {
			if _, ok := a.Lhs[0].(*ast.Ident); ok {
				e = a.Rhs[0]
			}
		}
	}
	if c, ok := ast.Unparen(e).(*ast.CallExpr); ok {
		if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
			if id, ok := ast.Unparen(sel.X).(*ast.Ident); ok && t.info.Uses[id] == recv {
				return c, id, sel.Sel.Name
			}
		}
	}
	return nil, nil, ""
}

func (s *sysHTTPServer) fields(t *translator, lit *ast.CompositeLit) {
	for _, el := range lit.Elts {
		kv := el.(*ast.KeyValueExpr)
		switch kv.Key.(*ast.Ident).Name {
		case "Handler":
		case "Addr":
			s.addr = kv.Value
		case "BaseContext":
			// An immutable local can be read at Serve time without
			// having to model an arbitrary call on a net.Listener.
			if f, ok := ast.Unparen(kv.Value).(*ast.FuncLit); ok && len(f.Body.List) == 1 {
				if r, ok := f.Body.List[0].(*ast.ReturnStmt); ok && len(r.Results) == 1 {
					if id, ok := ast.Unparen(r.Results[0]).(*ast.Ident); ok {
						if v, ok := t.info.Uses[id].(*types.Var); ok && sysContext(v.Type()) && !isGlobalVar(v) && !t.sysAssigned[v] {
							s.base = id
							continue
						}
					}
				}
			}
			t.unsupported(kv, "a Server.BaseContext other than a literal returning an unchanged local context in a concurrent program")
		default:
			t.unsupported(kv, "this http.Server field in a concurrent program")
		}
	}
}

// The server handle has a private atomic phase, a channel that Shutdown
// closes, and one for the listener to acknowledge that it has unregistered.
// Phase 0: not registered (possibly binding); 1: accepting; 2: shutting
// down; 3: stopped on an accept error, possibly with requests outstanding.
func (sf *sysFunc) httpSetup(s *sysHTTPServer, st ast.Stmt) {
	if st != s.init {
		return // mux and registrations: checked statically, dispatched below
	}
	addr := "(.lit 0)" // Go leaves Addr empty when it is omitted.
	if s.addr != nil {
		addr = sf.expr(s.addr)
	}
	address := sf.tmp()
	sf.emit(st, fmt.Sprintf(".assign %d %s", address, addr))
	phase, stop, done := sf.tmp(), sf.tmp(), sf.tmp()
	sf.emit(st, fmt.Sprintf(".alloc %d [(.lit 0)]", phase))
	sf.emit(st, fmt.Sprintf(".makeChan %d 0", stop))
	sf.emit(st, fmt.Sprintf(".makeChan %d 0", done))
	sf.emit(st, fmt.Sprintf(".assign %d (.snoc (.snoc (.snoc (.snoc .nil (.var %d)) (.var %d)) (.var %d)) (.var %d))", sf.local(s.obj), phase, stop, done, address))
}

func (sf *sysFunc) httpPart(server types.Object, index int) string {
	return fmt.Sprintf("(.index (.var %d) (.lit %d))", sf.local(server), index)
}

func (sf *sysFunc) httpCall(c *ast.CallExpr, s *sysHTTPServer) string {
	phase := sf.httpPart(s.obj, 0)
	stop := sf.httpPart(s.obj, 1)
	done := sf.httpPart(s.obj, 2)
	if c == s.listen {
		return sf.httpListen(c, s, phase, stop, done)
	}
	return sf.httpShutdown(c, phase, stop, done)
}

func (sf *sysFunc) httpListen(c *ast.CallExpr, s *sysHTTPServer, phase, stop, done string) string {
	sf.t.httpErrChanges(c)
	sf.t.httpEnvChanges(c, "a concurrent HTTP server")
	state, result := sf.tmp(), sf.tmp()
	v := fmt.Sprintf("(.var %d)", state)
	closed, failed, untrack, end := sf.newLabel(), sf.newLabel(), sf.newLabel(), sf.newLabel()
	// ListenAndServe first checks inShutdown, then calls net.Listen.
	// A bind error can win even if Shutdown ran during net.Listen.
	sf.emit(c, fmt.Sprintf(".load %d %s true", state, phase))
	sf.jz(c, "(.not "+v+")", closed)
	sf.jz(c, sf.choice(c), failed)
	sf.emit(c, fmt.Sprintf(".cas %d %s (.lit 0) (.lit 1)", state, phase))
	sf.jz(c, v, closed)
	if s.base != nil {
		sf.check(s.base, sf.expr(s.base)) // nil from BaseContext panics
	}
	sf.startRequests(s, c)
	// startRequests has the reads of shared memory of the handlers. All else
	// that a handler does has an effect on its response only, so the model
	// does not run it: the program cannot see if a request is there, or what it
	// gets. Shutdown may see a busy server at any time, also after an accept
	// failure.
	for _, lit := range s.handlers {
		sf.checkHandler(lit)
	}
	// Accept can fail permanently, or wait for the listener to close.
	// If Shutdown has started, its error wins over the accept error.
	wait := sf.newLabel()
	sf.jz(c, sf.choice(c), wait)
	sf.emit(c, fmt.Sprintf(".load %d %s true", state, phase))
	sf.jz(c, "(.eq "+v+" (.lit 1))", untrack)
	// A fatal accept error has won. If Shutdown starts before the
	// deferred unregistration, it can still close this listener and
	// wait for it. Do not overwrite its phase in that case.
	sf.emit(c, fmt.Sprintf(".cas %d %s (.lit 1) (.lit 3)", state, phase))
	sf.emit(c, ".close "+done)
	sf.setLabel(failed)
	sf.emit(c, fmt.Sprintf(".assign %d %s", result, unknownText))
	sf.jmp(c, end)
	sf.setLabel(wait)
	sf.emit(c, fmt.Sprintf(".recv %s %d %d", stop, sf.tmp(), sf.tmp()))
	sf.setLabel(untrack)
	sf.emit(c, ".close "+done)
	sf.setLabel(closed)
	sf.emit(c, fmt.Sprintf(".assign %d (.lit %d)", result, sysHTTPClosed))
	sf.setLabel(end)
	return fmt.Sprintf("(.var %d)", result)
}

func (sf *sysFunc) httpShutdown(c *ast.CallExpr, phase, stop, done string) string {
	// Evaluate the argument first, but do not consult its Done channel
	// until there are outstanding requests. In particular, a cancelled
	// context does not turn a shutdown before registration into an error.
	ctx, old, result := sf.tmp(), sf.tmp(), sf.tmp()
	sf.emit(c, fmt.Sprintf(".assign %d %s", ctx, sf.exprOf(c.Args[0], sf.t.callee(c).Type().(*types.Signature).Params().At(0).Type())))
	sf.emit(c, fmt.Sprintf(".swap %d %s (.lit 2)", old, phase))
	sf.emit(c, ".close "+stop)
	sf.emit(c, fmt.Sprintf(".assign %d (.lit 0)", result))
	end, busy := sf.newLabel(), sf.newLabel()
	sf.jz(c, fmt.Sprintf("(.var %d)", old), end)
	sf.jz(c, fmt.Sprintf("(.eq (.var %d) (.lit 1))", old), busy)
	sf.emit(c, fmt.Sprintf(".recv %s %d %d", done, sf.tmp(), sf.tmp()))
	// A close error is possible only with a tracked listener.
	sf.jz(c, sf.choice(c), busy)
	sf.emit(c, fmt.Sprintf(".assign %d %s", result, unknownText))
	sf.jmp(c, end)
	sf.setLabel(busy)
	sf.jz(c, sf.choice(c), end) // idle before the deadline
	v := fmt.Sprintf("(.var %d)", ctx)
	sf.check(c, v)
	ch := fmt.Sprintf("(.sub (.mul (.lt (.lit 0) %s) %s) (.lit 1))", v, v)
	sf.emit(c, fmt.Sprintf(".recv %s %d %d", ch, sf.tmp(), sf.tmp()))
	sf.emit(c, fmt.Sprintf(".ctxErr %d %s", result, v))
	sf.setLabel(end)
	return fmt.Sprintf("(.var %d)", result)
}

// httpOnlyAddr gives the address of each server, as a text that the program can
// build without having an unknown string: it goes to the network, and s.Addr
// only to the functions that print. It gives none if the program uses an s.Addr
// in another way, as in a comparison or as the key of a map.
func (t *translator) httpOnlyAddr(order []*ast.FuncDecl) map[ast.Expr]bool {
	printed := map[ast.Expr]bool{}
	for _, fd := range order {
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			if c, ok := n.(*ast.CallExpr); ok && t.sysTextFunc(c) == "print" {
				for _, a := range c.Args {
					printed[ast.Unparen(a)] = true
				}
			}
			return true
		})
	}
	for sel := range t.sysHTTP.addresses {
		if !printed[sel] {
			return nil
		}
	}
	out := map[ast.Expr]bool{}
	for _, s := range t.sysHTTP.all {
		// Only the call or the sum itself: pick(fmt.Sprint(n)) gives the text to pick.
		for e := s.addr; e != nil; {
			e = ast.Unparen(e)
			out[e] = true
			sum, ok := e.(*ast.BinaryExpr)
			if !ok {
				break
			}
			e = sum.X // a + b + c is (a + b) + c
		}
	}
	return out
}
