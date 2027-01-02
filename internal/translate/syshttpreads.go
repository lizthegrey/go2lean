package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// Shared memory that the handlers of a server only read (#928).
//
// In Go, requests run at the same time as the program, and go on after
// ListenAndServe has returned. So a server whose handlers read captured memory
// has a goroutine in the model, from the registration of the server on
// (httpRequests). It does one of the reads of one of the handlers, at any time,
// and ends. The checks of the handler do not know the values.
//
// One read is enough for any number of requests to any of the handlers, with any
// number of reads:
//   - A request writes no shared memory, and what it reads goes nowhere but to
//     its response. So the other goroutines cannot see that a read happened.
//   - A race is between two accesses, and one is a write, which no request
//     has. So one read and the write show it.
//   - A request that holds a lock delays the others, and always lets go, as it
//     only reads while it holds one: it never waits for a second lock (section,
//     jsonReads). Two requests that do could be in one deadlock of the program
//     (issue #1772). A delay gives no new state of their memory: they
//     could have been late without it. This needs that no goroutine can tell
//     a delay. TryLock could, and a system does not have it. Shutdown could
//     too, as it waits for the requests, but its model can always wait for a
//     busy server, whatever this goroutine does.
//
// A read can go through a node, a pointer that the handler took from a captured
// map. The goroutine then does the lookup first, for any entry, and keeps the
// pointer: the others can run before the read, and the map can have another
// pointer by then. A handler can find no node. Go then panics at the read, and
// net/http recovers, so the goroutine only ends. With a lock held, the lock
// would stay locked: see httpSection.
//
// The goroutine ends, so it does not hide a deadlock of the rest of the
// program (Conc.deadlocked needs a state with no step).

// httpRun is one read of a handler: some statements of it that follow each
// other.
type httpRun struct {
	list   []ast.Stmt
	values []types.Object                     // the new variables with a string, a number or a boolean
	finds  map[*ast.AssignStmt]*ast.IndexExpr // the lookups of a node
	uses   []types.Object                     // the nodes that it reads
	path   ast.Expr                           // e of f, err := os.Open(e), or nil
	seed   *ast.RangeStmt                     // a loop that sends the nodes of a map, or nil
	event  *httpStream                        // of e := <-stream, or nil
	json   ast.Expr                           // e of b, err := json.Marshal(e), or nil
}

// httpHandlerReads finds the reads of a handler.
type httpHandlerReads struct {
	t       *translator
	lit     *ast.FuncLit
	nodes   map[types.Object]*httpRun    // where the handler finds each node
	streams map[types.Object]*httpStream // the channels that the handler makes
}

func (t *translator) httpHandlerReads(lit *ast.FuncLit) (*httpHandlerReads, []*httpRun) {
	h := &httpHandlerReads{t: t, lit: lit, nodes: map[types.Object]*httpRun{}}
	lists := func(visit func([]ast.Stmt)) {
		ast.Inspect(lit.Body, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.BlockStmt:
				visit(n.List)
			case *ast.CommClause:
				visit(n.Body)
			}
			return true
		})
	}
	h.findStreams()
	// The events are nodes, each found where the handler takes it.
	ast.Inspect(lit.Body, func(n ast.Node) bool {
		if st, ok := n.(ast.Stmt); ok {
			if e, s := h.event(st); s != nil && sysPtr(s.elem) {
				h.nodes[e] = &httpRun{list: []ast.Stmt{st}, event: s}
			}
		}
		return true
	})
	// The names of the nodes first: a read needs them.
	lists(func(list []ast.Stmt) {
		for _, st := range list {
			if a, _ := h.find(st); a != nil {
				if n := h.defined(a.Lhs[0]); n != nil {
					h.nodes[n] = nil
				}
			}
		}
	})
	var runs []*httpRun
	lists(func(list []ast.Stmt) {
		for i := 0; i < len(list); i++ {
			r := h.read(list[i:])
			if r == nil {
				continue
			}
			runs = append(runs, r)
			for a := range r.finds {
				if n := h.defined(a.Lhs[0]); n != nil {
					h.nodes[n] = r
				}
			}
			i += len(r.list) - 1
		}
	})
	return h, runs
}

func (h *httpHandlerReads) defined(e ast.Expr) types.Object {
	id, _ := e.(*ast.Ident)
	return h.t.info.Defs[id]
}

// read gives the read that starts at list[0], or nil: a statement, or a
// section.
func (h *httpHandlerReads) read(list []ast.Stmt) *httpRun {
	r := &httpRun{finds: map[*ast.AssignStmt]*ast.IndexExpr{}}
	if h.one(r, list[0]) {
		r.list = list[:1]
		return r
	}
	if s, ok := list[0].(*ast.RangeStmt); ok && h.seed(s) != nil {
		r.list, r.seed = list[:1], s
		return r
	}
	if e := h.path(list[0]); e != nil {
		r.list, r.path = list[:1], e
		if root := h.root(e); h.isNode(root) {
			r.uses = append(r.uses, root)
		}
		return r
	}
	if e := h.marshal(list[0]); e != nil {
		r.list, r.json = list[:1], e
		if root := h.root(e); h.isNode(root) {
			r.uses = append(r.uses, root)
		}
		return r
	}
	return h.section(r, list)
}

// path gives e of f, err := os.Open(e), for a string e of captured memory or of
// a node. The open is not a part of a section: it can wait.
func (h *httpHandlerReads) path(st ast.Stmt) ast.Expr {
	a, ok := st.(*ast.AssignStmt)
	if !ok || len(a.Rhs) != 1 {
		return nil
	}
	c, ok := ast.Unparen(a.Rhs[0]).(*ast.CallExpr)
	if !ok || len(c.Args) != 1 || !isPkgFunc(h.t.info, c, "os", "Open") || h.root(c.Args[0]) == nil {
		return nil
	}
	return c.Args[0]
}

func (h *httpHandlerReads) isNode(obj types.Object) bool {
	_, node := h.nodes[obj]
	return node
}

// one adds x := e or n, ok := m[k] to the read r.
func (h *httpHandlerReads) one(r *httpRun, st ast.Stmt) bool {
	if a, ix := h.find(st); a != nil {
		r.finds[a] = ix
		return true
	}
	x, e := h.t.httpDecl(st)
	if x == nil {
		return false
	}
	root := h.root(e)
	b, ok := types.Unalias(h.t.info.TypeOf(e)).(*types.Basic)
	// fmt can run a method of a type with a name.
	if root == nil || !ok || b.Info()&(types.IsString|types.IsInteger|types.IsBoolean) == 0 {
		return false
	}
	r.values = append(r.values, x)
	if _, node := h.nodes[root]; node {
		r.uses = append(r.uses, root)
	}
	return true
}

// section adds m.Lock(), reads, and m.Unlock() (or RLock and RUnlock). A panic
// in it would leave the lock locked. So it reads through no node, as there may
// be none, but for the one that has the lock: with no node, Go panics before it
// has the lock.
func (h *httpHandlerReads) section(r *httpRun, list []ast.Stmt) *httpRun {
	m, name, root := h.lock(list[0])
	until := map[string]string{"Lock": "Unlock", "RLock": "RUnlock"}[name]
	if until == "" {
		return nil
	}
	for i, st := range list[1:] {
		if u, name, _ := h.lock(st); name == until && u == m {
			r.list = list[:i+2]
			if _, node := h.nodes[root]; node {
				r.uses = append(r.uses, root)
			}
			return r
		}
		before := len(r.uses)
		if !h.one(r, st) || len(r.uses) > before && r.uses[before] != root {
			return nil
		}
	}
	return nil
}

// find matches n := m[k] and n, ok := m[k] for a captured map m of pointers to
// structs. The caller checks the key.
func (h *httpHandlerReads) find(st ast.Stmt) (*ast.AssignStmt, *ast.IndexExpr) {
	a, ok := st.(*ast.AssignStmt)
	if !ok || a.Tok != token.DEFINE || len(a.Rhs) != 1 || len(a.Lhs) > 2 {
		return nil, nil
	}
	ix, ok := ast.Unparen(a.Rhs[0]).(*ast.IndexExpr)
	if !ok || !sysMapPtr(h.t.info.TypeOf(ix.X)) || !h.captured(h.root(ix.X)) {
		return nil, nil
	}
	for _, l := range a.Lhs {
		if id, ok := l.(*ast.Ident); !ok || id.Name != "_" && h.t.info.Defs[id] == nil {
			return nil, nil // a variable that exists
		}
	}
	return a, ix
}

// lock gives the text of the lock, the name of the method and the variable of
// a call of a sync.Mutex or a sync.RWMutex.
func (h *httpHandlerReads) lock(st ast.Stmt) (lock, method string, root types.Object) {
	s, ok := st.(*ast.ExprStmt)
	if !ok {
		return "", "", nil
	}
	c, ok := ast.Unparen(s.X).(*ast.CallExpr)
	if !ok {
		return "", "", nil
	}
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return "", "", nil
	}
	root = h.root(sel.X)
	path, name, _ := sysNamed(h.t.info.TypeOf(sel.X))
	if root == nil || path != "sync" || name != "Mutex" && name != "RWMutex" {
		return "", "", nil
	}
	return types.ExprString(ast.Unparen(sel.X)), sel.Sel.Name, root
}

// root gives the variable of x and of x.f, for a captured x and for a node.
func (h *httpHandlerReads) root(e ast.Expr) types.Object {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		v := h.t.info.Uses[e]
		if _, node := h.nodes[v]; node || h.captured(v) {
			return v
		}
	case *ast.SelectorExpr:
		if sel := h.t.info.Selections[e]; sel != nil && sel.Kind() == types.FieldVal && len(sel.Index()) == 1 {
			return h.root(e.X)
		}
	}
	return nil
}

// captured says that obj is a variable of the function around the handler.
func (h *httpHandlerReads) captured(obj types.Object) bool {
	v, ok := obj.(*types.Var)
	return ok && !isGlobalVar(v) && v.Pkg() == h.t.pkg && (v.Pos() < h.lit.Pos() || h.lit.End() <= v.Pos())
}

// chain adds r to the reads of chain, after the lookups of its nodes. A lookup
// can be in the section of another node, whose lookup comes first, and so on. If
// one were not there, its node would stay nil, and the goroutine would end before
// the reads after it.
func (h *httpHandlerReads) chain(chain []*httpRun, r *httpRun) []*httpRun {
	for _, n := range r.uses {
		// nil: the lookup is no read, which body reports.
		if d := h.nodes[n]; d != nil && d != r && !slices.Contains(chain, d) {
			chain = h.chain(chain, d)
		}
	}
	return append(chain, r)
}

// httpReads makes the function of the goroutine that does the reads of each
// handler that has some, and gives them in the order of the code.
func (t *translator) httpReads(servers []*sysHTTPServer) []*ast.FuncDecl {
	var out []*ast.FuncDecl
	for _, s := range servers {
		for _, lit := range s.handlers {
			h, runs := t.httpHandlerReads(lit)
			used := map[*httpRun]bool{}
			for _, r := range runs {
				for _, n := range r.uses {
					used[h.nodes[n]] = true
				}
			}
			// The literal has the place of the handler, so that sysCaptures
			// finds the same variables around it.
			body := &ast.BlockStmt{Lbrace: lit.Body.Lbrace, Rbrace: lit.Body.Rbrace}
			// And the maps that a stream is in.
			ast.Inspect(lit.Body, func(n ast.Node) bool {
				if st, ok := n.(*ast.ExprStmt); ok {
					if _, s := h.store(st); s != nil {
						body.List = append(body.List, st)
					}
				}
				return true
			})
			var chains [][]*httpRun
			for _, r := range runs {
				body.List = append(body.List, r.list...)
				if used[r] {
					continue // it is in the chain of the read that uses its node
				}
				chains = append(chains, h.chain(nil, r))
			}
			// A read in no chain, or before the lookup of its node, would be
			// lost, and with it a race. chain gives neither: refuse them anyway.
			done := map[*httpRun]bool{}
			for _, chain := range chains {
				found := map[types.Object]bool{}
				for _, r := range chain {
					ok := true
					for _, n := range r.uses {
						ok = ok && found[n]
					}
					for a := range r.finds {
						found[h.defined(a.Lhs[0])] = true
					}
					if r.event != nil {
						e, _ := h.event(r.list[0])
						found[e] = true
					}
					done[r] = done[r] || ok
				}
			}
			for _, r := range runs {
				if !done[r] {
					t.unsupported(r.list[0], "this HTTP handler statement (a read of a node that the model cannot follow)")
				}
			}
			if len(chains) == 0 {
				continue
			}
			req := &ast.FuncLit{Type: &ast.FuncType{Func: lit.Type.Func, Params: &ast.FieldList{}}, Body: body}
			t.info.Types[req] = types.TypeAndValue{Type: types.NewSignatureType(nil, nil, nil, nil, nil, false)}
			t.sysHTTP.requests[lit] = req
			t.sysHTTP.reads[req] = chains
			out = append(out, t.sysLit(req))
		}
	}
	return out
}

// httpRequests translates the function that httpReads makes: one of the reads,
// after the lookups of its nodes.
func (sf *sysFunc) httpRequests(chains [][]*httpRun, index map[*ast.FuncDecl]int) {
	end := sf.newLabel()
	for i, chain := range chains {
		next := sf.newLabel()
		at := chain[0].list[0]
		if i < len(chains)-1 {
			sf.either(at, next)
		}
		for _, r := range chain {
			for _, n := range r.uses {
				k, _ := ptrSlot(sysStruct(n.Type()))
				sf.jz(r.list[0], fmt.Sprintf("(.var %d)", sf.local(n)+k), end)
			}
			for _, st := range r.list {
				if a, ok := st.(*ast.AssignStmt); ok && r.finds[a] != nil {
					sf.anyNode(a, r.finds[a])
				} else if r.event != nil {
					sf.anyEvent(sf.t.info.Defs[a.Lhs[0].(*ast.Ident)], r.event, st)
				} else if r.seed != nil {
					sf.emit(st, fmt.Sprintf(".assign %d %s", sf.tmp(), sf.expr(r.seed.X)))
				} else if r.json != nil {
					sf.marshalReads(r.json)
				} else if r.path != nil {
					sf.emit(st, fmt.Sprintf(".assign %d %s", sf.tmp(), sf.expr(r.path)))
				} else {
					sf.stmt(st, index)
				}
			}
		}
		sf.jmp(at, end)
		sf.setLabel(next)
	}
	sf.setLabel(end)
}

// either goes on here or at the label other. It is choice with no variable.
func (sf *sysFunc) either(at ast.Node, other int) {
	v, ok, here := sf.tmp(), sf.tmp(), sf.newLabel()
	sf.fixups = append(sf.fixups, fixup{at: sf.emit(at, ""), render: func(target func(int) int) string {
		recv := fmt.Sprintf(".recv (.lit 0) %d %d", v, ok)
		return fmt.Sprintf(".select [%s %d, %s %d] none", recv, target(here), recv, target(other))
	}})
	sf.setLabel(here)
}

// anyNode gives the variable of n := m[k] the pointer of any entry of m. It
// stays nil if there is none.
func (sf *sysFunc) anyNode(a *ast.AssignStmt, ix *ast.IndexExpr) {
	sf.anyEntry(sf.t.info.Defs[a.Lhs[0].(*ast.Ident)], ix.X, a)
}

func (sf *sysFunc) anyEntry(n types.Object, from ast.Expr, a ast.Node) {
	v := sf.expr(from)
	if n == nil {
		sf.emit(a, fmt.Sprintf(".assign %d %s", sf.tmp(), v))
		return // _, ok := m[k]
	}
	sf.entryOf(sf.local(n), sf.width(n.Type()), v, a)
}

// entryOf gives the locals from base on the pointer of any entry of the map v.
// They keep their values, 0, if there is none.
func (sf *sysFunc) entryOf(base, width int, v string, a ast.Node) {
	m, i := sf.tmp(), sf.tmp()
	sf.emit(a, fmt.Sprintf(".assign %d %s", m, v))
	pick, got, none := sf.newLabel(), sf.newLabel(), sf.newLabel()
	sf.jz(a, fmt.Sprintf("(.len (.var %d))", m), none)
	sf.setLabel(pick)
	sf.jz(a, fmt.Sprintf("(.lt (.add (.var %d) (.lit 1)) (.len (.var %d)))", i, m), got)
	sf.either(a, got)
	sf.emit(a, fmt.Sprintf(".assign %d (.add (.var %d) (.lit 1))", i, i))
	sf.jmp(a, pick)
	sf.setLabel(got)
	// An entry is the list of its key and its value.
	sf.unpack(base, width, fmt.Sprintf("(.index (.index (.var %d) (.var %d)) (.lit 1))", m, i), a)
	sf.setLabel(none)
	sf.emit(a, fmt.Sprintf(".assign %d (.lit 0)", m)) // fewer states
	sf.emit(a, fmt.Sprintf(".assign %d (.lit 0)", i))
}

// startRequests starts the goroutine of the reads, for any one of the handlers.
// One goroutine for each of them would have no other race, and its states
// multiply with those of the others.
func (sf *sysFunc) startRequests(s *sysHTTPServer, at ast.Node) {
	var reqs []*ast.FuncLit
	for _, lit := range s.handlers {
		if req := sf.t.sysHTTP.requests[lit]; req != nil {
			reqs = append(reqs, req)
		}
	}
	end := sf.newLabel()
	for i, req := range reqs {
		next := sf.newLabel()
		if i < len(reqs)-1 {
			sf.either(at, next)
		}
		sf.spawn(req, at)
		sf.jmp(at, end)
		sf.setLabel(next)
	}
	sf.setLabel(end)
}
