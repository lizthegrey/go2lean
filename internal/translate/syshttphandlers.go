package translate

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
)

// A request handled by a private ServeMux. Only the server supplies w. No
// other Go code can see the headers, the output or a local of the handler,
// even if the server calls it again before it returns. The server accounts
// for requests still in progress at shutdown. Here we check each body: with
// its reads of shared memory (syshttpreads.go) out of the way, no step of it
// is one that the program can see. So the model does not have them, and this
// makes no instructions.
//
// A handler can block (a write or a flush to a client that does not read, a
// wait for the request) or loop forever. Only Shutdown waits for a handler, and
// its model has a server that stays busy. Everything else can run at any
// point of the handler.
//
// In particular, do not use this for an arbitrary ResponseWriter: its
// methods can run code of the program, change shared memory or panic.
type sysHTTPHandler struct {
	*sysFunc
	reads  *httpHandlerReads
	writer *types.Var
	req    *types.Var
	// The error of a write or of a use of a file, in a variable of the
	// handler, can only be tested against nil.
	errs map[types.Object]bool
	// The strings of the request, in variables of the handler that nothing
	// assigns again. The model does not know the text.
	texts map[types.Object]bool
	// The numbers and booleans that it read from shared memory.
	values map[types.Object]bool
	// The results of json.Marshal, in variables that nothing assigns again.
	bytes map[types.Object]bool
	// The ok of n, ok := m[k].
	found map[types.Object]bool
	// The files that the handler opened and the scanners on them, in
	// variables that nothing assigns again. No other code has them.
	files, scanners map[types.Object]bool
	// The loops (true) and the selects (false) around the statement.
	around []bool
}

// checkHandler reports what the model cannot have in a handler.
func (sf *sysFunc) checkHandler(lit *ast.FuncLit) {
	sig := sf.t.info.Types[lit].Type.(*types.Signature)
	reads, _ := sf.t.httpHandlerReads(lit)
	h := sysHTTPHandler{
		sysFunc:  sf,
		reads:    reads,
		writer:   sig.Params().At(0),
		req:      sig.Params().At(1),
		found:    map[types.Object]bool{},
		errs:     map[types.Object]bool{},
		texts:    map[types.Object]bool{},
		values:   map[types.Object]bool{},
		bytes:    map[types.Object]bool{},
		files:    map[types.Object]bool{},
		scanners: map[types.Object]bool{},
	}
	h.body(lit.Body.List, nil)
}

func (h *sysHTTPHandler) variable(e ast.Expr) types.Object {
	id, _ := ast.Unparen(e).(*ast.Ident)
	return h.t.info.Uses[id]
}

// method recognizes a direct call of a method of the server's writer, the
// Header it returns, or a write error. The caller checks the receiver.
func (h *sysHTTPHandler) method(c *ast.CallExpr, name string) ast.Expr {
	s, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok || s.Sel.Name != name {
		return nil
	}
	if sel := h.t.info.Selections[s]; sel == nil || sel.Kind() != types.MethodVal || len(sel.Index()) != 1 {
		return nil
	}
	return ast.Unparen(s.X)
}

// The arguments that we omit must have no effects, including a panic.
// For fmt the dynamic type matters too: a named string can have methods.
func (h *sysHTTPHandler) text(e ast.Expr) bool {
	return h.texts[h.variable(e)] || h.constText(e)
}

func (h *sysHTTPHandler) constText(e ast.Expr) bool {
	tv := h.t.info.Types[e]
	return tv.Value != nil && tv.Value.Kind() == constant.String && types.Identical(tv.Type, types.Typ[types.String])
}

func (h *sysHTTPHandler) write(c *ast.CallExpr) bool {
	if len(c.Args) == 1 && h.variable(h.method(c, "Write")) == h.writer {
		if h.bytes[h.variable(c.Args[0])] {
			return true
		}
		arg, ok := ast.Unparen(c.Args[0]).(*ast.CallExpr)
		return ok && len(arg.Args) == 1 && h.t.info.Types[arg.Fun].IsType() &&
			byteSlice(h.t.info.TypeOf(arg)) && (h.text(arg.Args[0]) || h.t.httpPages()[h.variable(arg.Args[0])])
	}
	if len(c.Args) < 2 || !isPkgFunc(h.t.info, c, "fmt", "Fprintf") || h.variable(c.Args[0]) != h.writer {
		return false
	}
	for _, a := range c.Args[1:] {
		if !h.text(a) && !h.values[h.variable(a)] && !h.bytes[h.variable(a)] {
			return false
		}
	}
	return true
}

// stat matches os.Stat of a constant path. It changes nothing, and any
// result is possible: another program can change the file at any time. The
// caller discards the os.FileInfo.
func (h *sysHTTPHandler) stat(c *ast.CallExpr) bool {
	return len(c.Args) == 1 && isPkgFunc(h.t.info, c, "os", "Stat") && h.constText(c.Args[0])
}

// serveFile matches http.ServeFile of a constant path. It only reads the
// file and the request, writes the response and gives no error. The server
// made the request, and a handler can only read it, so none of its methods
// is code of the program. For several ranges it also reads
// crypto/rand.Reader, which can be code of the program: see sysHTTPVars.
func (h *sysHTTPHandler) serveFile(c *ast.CallExpr) bool {
	return len(c.Args) == 3 && isPkgFunc(h.t.info, c, "net/http", "ServeFile") &&
		h.variable(c.Args[0]) == h.writer && h.variable(c.Args[1]) == h.req && h.constText(c.Args[2])
}

// Header.Set and http.Error write only to the response. In particular,
// http.Error does not imply that the client receives that status (a write
// may already have committed a response), and it ignores the write error.
func (h *sysHTTPHandler) output(c *ast.CallExpr, nonnil types.Object) bool {
	if header, ok := h.method(c, "Set").(*ast.CallExpr); ok {
		return len(c.Args) == 2 && h.variable(h.method(header, "Header")) == h.writer &&
			h.constText(c.Args[0]) && h.text(c.Args[1])
	}
	if len(c.Args) != 3 || !isPkgFunc(h.t.info, c, "net/http", "Error") || h.variable(c.Args[0]) != h.writer {
		return false
	}
	v := h.t.info.Types[c.Args[2]].Value
	if v == nil || v.Kind() != constant.Int {
		return false
	}
	code, ok := constant.Int64Val(v)
	if !ok || code < 400 || code > 599 {
		return false
	}
	if h.text(c.Args[1]) {
		return true
	}
	msg, ok := ast.Unparen(c.Args[1]).(*ast.CallExpr)
	return ok && nonnil != nil && h.variable(h.method(msg, "Error")) == nonnil
}

// flush matches w.(http.Flusher).Flush(). The writers of net/http all have
// the method, for HTTP/1 and HTTP/2, so the assertion cannot panic. Like a
// write, a flush can only commit and send the response; it reports no error,
// and a later write has both outcomes anyway. Only this form is accepted: a
// flusher in a variable would be another name of the writer.
func (h *sysHTTPHandler) flush(c *ast.CallExpr) bool {
	a, ok := h.method(c, "Flush").(*ast.TypeAssertExpr)
	if !ok || a.Type == nil || h.variable(a.X) != h.writer {
		return false
	}
	path, name, ptr := sysNamed(h.t.info.TypeOf(a.Type))
	return path == "net/http" && name == "Flusher" && !ptr
}

// fresh matches x := r.PathValue("name"), x := s.Text() for a scanner s and
// x := bufio.NewScanner(f) for a file f, with a new x. A nil f is no panic: its
// Read gives an error.
func (h *sysHTTPHandler) fresh(s *ast.AssignStmt) bool {
	if s.Tok != token.DEFINE || len(s.Lhs) != 1 || len(s.Rhs) != 1 {
		return false
	}
	id, _ := s.Lhs[0].(*ast.Ident)
	c, ok := ast.Unparen(s.Rhs[0]).(*ast.CallExpr)
	if id == nil || !ok {
		return false
	}
	x := h.t.info.Defs[id]
	switch {
	case len(c.Args) == 1 && h.variable(h.method(c, "PathValue")) == h.req && h.constText(c.Args[0]):
		h.texts[x] = true
	case h.scanners[h.variable(h.method(c, "Text"))]:
		h.texts[x] = true
	case len(c.Args) == 1 && isPkgFunc(h.t.info, c, "bufio", "NewScanner") && h.files[h.variable(c.Args[0])]:
		h.scanners[x] = true
	default:
		return false
	}
	return true
}

// open matches f, err := os.Open("path") with a new f, and rejects a path that
// is not a constant or captured memory (httpHandlerReads.path). The
// file is only read. Its methods give an error if f is nil, and do not panic.
func (h *sysHTTPHandler) open(s *ast.AssignStmt) bool {
	if s.Tok != token.DEFINE || len(s.Lhs) != 2 || len(s.Rhs) != 1 {
		return false
	}
	id, _ := s.Lhs[0].(*ast.Ident)
	c, ok := ast.Unparen(s.Rhs[0]).(*ast.CallExpr)
	if id == nil || id.Name == "_" || !ok || len(c.Args) != 1 || !isPkgFunc(h.t.info, c, "os", "Open") {
		return false
	}
	f := h.t.info.Defs[id]
	if f == nil || !h.setErr(s, s.Lhs[1], c) {
		return false
	}
	if !h.constText(c.Args[0]) && h.reads.path(s) == nil {
		// Go on with f, so that its uses are no errors of their own.
		h.errorf(c.Args[0], "this HTTP handler statement (os.Open of a path that is not a constant or captured memory)")
	}
	h.files[f] = true
	return true
}

// close matches f.Close() for a file f of the handler. A second one is only an
// error.
func (h *sysHTTPHandler) close(c *ast.CallExpr) bool {
	return h.files[h.variable(h.method(c, "Close"))]
}

// seek matches f.Seek(offset, whence) with constants.
func (h *sysHTTPHandler) seek(c *ast.CallExpr) bool {
	return len(c.Args) == 2 && h.files[h.variable(h.method(c, "Seek"))] &&
		h.t.info.Types[c.Args[0]].Value != nil && h.t.info.Types[c.Args[1]].Value != nil
}

// wait matches <-r.Context().Done() and <-time.After(d) with a constant d. The
// context ends when the client goes away, when the server's BaseContext ends
// or when the handler returns, so at any time as far as the model knows. The
// server made it from a context of the library, so no method is code of the
// program.
func (h *sysHTTPHandler) wait(st ast.Stmt) bool {
	s, ok := st.(*ast.ExprStmt)
	if !ok {
		return false
	}
	recv, ok := ast.Unparen(s.X).(*ast.UnaryExpr)
	if !ok || recv.Op != token.ARROW {
		return false
	}
	c, ok := ast.Unparen(recv.X).(*ast.CallExpr)
	if !ok {
		return false
	}
	if len(c.Args) == 1 && isPkgFunc(h.t.info, c, "time", "After") {
		return h.t.info.Types[c.Args[0]].Value != nil
	}
	ctx, ok := h.method(c, "Done").(*ast.CallExpr)
	return ok && h.variable(h.method(ctx, "Context")) == h.req
}

// sel checks a select on waits, also with a default. Any case can be the one that
// runs.
func (h *sysHTTPHandler) sel(s *ast.SelectStmt, nonnil types.Object) bool {
	if len(s.Body.List) == 0 {
		return false
	}
	for _, cl := range s.Body.List {
		if comm := cl.(*ast.CommClause).Comm; comm != nil && !h.wait(comm) && !h.event(comm) {
			return false
		}
	}
	h.around = append(h.around, false)
	for _, cl := range s.Body.List {
		h.body(cl.(*ast.CommClause).Body, nonnil)
	}
	h.around = h.around[:len(h.around)-1]
	return true
}

// loop checks for { … } and for s.Scan() { … }.
func (h *sysHTTPHandler) loop(s *ast.ForStmt, nonnil types.Object) bool {
	if s.Init != nil || s.Post != nil {
		return false
	}
	if s.Cond != nil {
		if c, ok := ast.Unparen(s.Cond).(*ast.CallExpr); !ok || !h.scanners[h.variable(h.method(c, "Scan"))] {
			return false
		}
	}
	if nonnil != nil && h.assigns(s, nonnil) {
		nonnil = nil // from the second iteration on, it can be nil
	}
	h.around = append(h.around, true)
	h.body(s.Body.List, nonnil)
	h.around = h.around[:len(h.around)-1]
	return true
}

// event matches e := <-stream for a stream of the handler (syshttpstream.go). A
// node is one of h.reads.
func (h *sysHTTPHandler) event(st ast.Stmt) bool {
	e, s := h.reads.event(st)
	if s == nil {
		return false
	}
	if b, ok := types.Unalias(s.elem).(*types.Basic); ok && b.Info()&types.IsString != 0 {
		h.texts[e] = true
	} else if ok {
		h.values[e] = true
	}
	return true
}

// streamID matches id := rand.Int() and stream := make(chan T, n).
func (h *sysHTTPHandler) streamID(s *ast.AssignStmt) bool {
	if x, _ := h.reads.makeStream(s); x != nil {
		return true
	}
	x, e := h.t.httpDecl(s)
	c, ok := e.(*ast.CallExpr)
	if x == nil || !ok || len(c.Args) != 0 || !isPkgFunc(h.t.info, c, "math/rand", "Int") && !isPkgFunc(h.t.info, c, "math/rand/v2", "Int") {
		return false
	}
	h.values[x] = true
	return true
}

// streamCall matches m.Store(k, stream) and m.Delete(k) for a map m of streams.
// Neither waits, and no other goroutine can see it.
func (h *sysHTTPHandler) streamCall(c *ast.CallExpr) bool {
	for m := range h.t.sysHTTP.streams {
		if id, name := h.t.httpMapCall(c, m); id != nil && h.streamKey(c.Args[0]) {
			return name == "Delete" || name == "Store" && h.reads.stream(c.Args[1]) != nil
		}
	}
	return false
}

// streamKey says that the key of a stream can be a key of a sync.Map: a value
// of another type can panic.
func (h *sysHTTPHandler) streamKey(e ast.Expr) bool {
	return h.t.info.Types[e].Value != nil || h.text(e) || h.values[h.variable(e)]
}

// streamDelete matches the call of defer m.Delete(k), and of defer func() {
// m.Delete(k) }().
func (h *sysHTTPHandler) streamDelete(c *ast.CallExpr) bool {
	if lit, ok := ast.Unparen(c.Fun).(*ast.FuncLit); ok && len(c.Args) == 0 && len(lit.Body.List) == 1 {
		st, ok := lit.Body.List[0].(*ast.ExprStmt)
		if !ok {
			return false
		}
		if c, ok = ast.Unparen(st.X).(*ast.CallExpr); !ok {
			return false
		}
	}
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	return ok && sel.Sel.Name == "Delete" && h.streamCall(c)
}

func (h *sysHTTPHandler) jump(s *ast.BranchStmt) bool {
	if s.Label != nil {
		return false
	}
	return s.Tok == token.BREAK && len(h.around) > 0 || s.Tok == token.CONTINUE && slices.Contains(h.around, true)
}

// assign matches _, err := e, _, err = e and err := s.Err(), for the calls
// whose result a handler can only test for an error.
func (h *sysHTTPHandler) assign(s *ast.AssignStmt) bool {
	if len(s.Rhs) != 1 {
		return false
	}
	c, ok := ast.Unparen(s.Rhs[0]).(*ast.CallExpr)
	if !ok {
		return false
	}
	switch len(s.Lhs) {
	case 1:
		return h.scanners[h.variable(h.method(c, "Err"))] && h.setErr(s, s.Lhs[0], c)
	case 2:
		n, _ := ast.Unparen(s.Lhs[0]).(*ast.Ident)
		return n != nil && n.Name == "_" && (h.write(c) || h.stat(c) || h.seek(c)) && h.setErr(s, s.Lhs[1], c)
	}
	return false
}

// setErr gives the variable lhs of the assignment s the unknown error of c.
func (h *sysHTTPHandler) setErr(s *ast.AssignStmt, lhs ast.Expr, c *ast.CallExpr) bool {
	err, _ := ast.Unparen(lhs).(*ast.Ident)
	if err == nil {
		return false
	}
	if err.Name == "_" {
		return true
	}
	if obj := h.t.info.Defs[err]; obj != nil {
		h.errs[obj] = true
		return true
	}
	// Only a variable that the handler itself declared: no assignment to a
	// captured variable. See body for the guards that this ends.
	return h.errs[h.t.info.Uses[err]]
}

// assigns tells if code in st, at any depth, assigns the variable obj.
func (h *sysHTTPHandler) assigns(st ast.Stmt, obj types.Object) bool {
	found := false
	ast.Inspect(st, func(n ast.Node) bool {
		if s, ok := n.(*ast.AssignStmt); ok {
			for _, l := range s.Lhs {
				found = found || h.variable(l) == obj
			}
		}
		return !found
	})
	return found
}

// keys says that the handler can have each key of the lookups of r with no
// effect: a constant, a text or a number.
func (h *sysHTTPHandler) keys(r *httpRun) bool {
	for _, ix := range r.finds {
		if h.t.info.Types[ix.Index].Value == nil && !h.text(ix.Index) && !h.values[h.variable(ix.Index)] {
			return false
		}
	}
	return true
}

// foundTest says that e is ok or !ok for the ok of a lookup.
func (h *sysHTTPHandler) foundTest(e ast.Expr) bool {
	e = ast.Unparen(e)
	if not, isNot := e.(*ast.UnaryExpr); isNot && not.Op == token.NOT {
		return h.foundTest(not.X)
	}
	return h.found[h.variable(e)]
}

func (h *sysHTTPHandler) branch(s *ast.IfStmt) bool {
	other, _ := s.Else.(*ast.BlockStmt)
	if s.Else != nil && other == nil {
		return false
	}
	if h.foundTest(s.Cond) && s.Init == nil {
		h.arms(s, other, nil, nil)
		return true
	}
	test, ok := ast.Unparen(s.Cond).(*ast.BinaryExpr)
	if !ok || !isNil(h.t.info, test.Y) {
		return false
	}
	if s.Init != nil {
		if init, ok := s.Init.(*ast.AssignStmt); !ok || !h.assign(init) {
			return false
		}
	}
	err := h.variable(test.X)
	if !h.errs[err] || test.Op != token.EQL && test.Op != token.NEQ {
		return false
	}
	var yes, no types.Object = err, nil
	if test.Op == token.EQL {
		yes, no = no, yes
	}
	h.arms(s, other, yes, no)
	return true
}

// arms checks the blocks of an if. yes and no are the errors that are not nil in
// each.
func (h *sysHTTPHandler) arms(s *ast.IfStmt, other *ast.BlockStmt, yes, no types.Object) {
	h.body(s.Body.List, yes)
	if other != nil {
		h.body(other.List, no)
	}
}

// body checks the statements of a block. nonnil is an error variable that a
// test around the block showed not to be nil, until a statement assigns it again.
func (h *sysHTTPHandler) body(list []ast.Stmt, nonnil types.Object) {
	read := 0
	for i, st := range list {
		if read--; read >= 0 {
			continue // a part of the read before
		}
		if i > 0 && nonnil != nil && h.assigns(list[i-1], nonnil) {
			nonnil = nil
		}
		if r := h.reads.read(list[i:]); r != nil && r.path == nil && r.json == nil && h.keys(r) {
			// The goroutine of the reads does it (syshttpreads.go).
			for _, v := range r.values {
				if v.Type().Underlying().(*types.Basic).Info()&types.IsString != 0 {
					h.texts[v] = true
				} else {
					h.values[v] = true
				}
			}
			for _, st := range r.list {
				if a, _ := st.(*ast.AssignStmt); r.finds[a] != nil && len(a.Lhs) == 2 {
					if ok := h.t.info.Defs[a.Lhs[1].(*ast.Ident)]; ok != nil {
						h.found[ok] = true
					}
				}
			}
			read = len(r.list) - 1
			continue
		}
		switch s := st.(type) {
		case *ast.EmptyStmt, *ast.ReturnStmt:
			continue
		case *ast.ExprStmt:
			if c, ok := ast.Unparen(s.X).(*ast.CallExpr); ok && (h.output(c, nonnil) || h.write(c) || h.flush(c) || h.serveFile(c) || h.close(c) || h.streamCall(c)) || h.wait(s) {
				continue
			}
		case *ast.AssignStmt:
			if h.assign(s) || h.open(s) || h.fresh(s) || h.event(s) || h.streamID(s) || h.marshal(s) {
				continue
			}
		case *ast.DeferStmt:
			if h.close(s.Call) || h.streamDelete(s.Call) {
				continue // it runs when the handler has no more effects
			}
		case *ast.IfStmt:
			if h.branch(s) {
				continue
			}
		case *ast.ForStmt:
			if h.loop(s, nonnil) {
				continue
			}
		case *ast.SelectStmt:
			if h.sel(s, nonnil) {
				continue
			}
		case *ast.BranchStmt:
			if h.jump(s) {
				continue
			}
		}
		h.errorf(st, "this HTTP handler statement (only the server's writer, constant Header().Set, Write, fmt.Fprintf, http.Error, http.ServeFile or w.(http.Flusher).Flush(), os.Stat, r.PathValue, a constant os.Open with Close, Seek and a bufio.Scanner on it, a local error of one of these tested against nil, for with no condition or with Scan, a wait for r.Context().Done() or time.After, break, continue, return, and x := e for captured memory e or a node from a captured map, alone or between Lock and Unlock, a stream of events in a sync.Map, and b, err := json.Marshal(n) of a node n or a captured struct)")
	}
}
