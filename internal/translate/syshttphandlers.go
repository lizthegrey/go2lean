package translate

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
)

// A request handled by a private ServeMux. Only the server supplies w. No
// other Go code can see the headers, the output or a local of the handler,
// even if the server calls it again before it returns. The server accounts
// for requests still in progress at shutdown. Here we check each body and
// translate its control flow, with both outcomes of each observed write.
//
// In particular, do not use this for an arbitrary ResponseWriter: its
// methods can run code of the program, change shared memory or panic.
type sysHTTPHandler struct {
	*sysFunc
	writer *types.Var
	done   int
	// A write error is immutable and can only be tested against nil.
	// The expression is a boolean (1 for a non-nil error), not an error
	// value that the program can compare with other errors.
	writes map[types.Object]string
}

func (sf *sysFunc) httpHandler(lit *ast.FuncLit) {
	sig := sf.t.info.Types[lit].Type.(*types.Signature)
	h := sysHTTPHandler{
		sysFunc: sf,
		writer:  sig.Params().At(0),
		done:    sf.newLabel(),
		writes:  map[types.Object]string{},
	}
	h.body(lit.Body, nil)
	sf.setLabel(h.done)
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
	tv := h.t.info.Types[e]
	return tv.Value != nil && tv.Value.Kind() == constant.String && types.Identical(tv.Type, types.Typ[types.String])
}

func (h *sysHTTPHandler) write(c *ast.CallExpr) bool {
	if len(c.Args) == 1 && h.variable(h.method(c, "Write")) == h.writer {
		arg, ok := ast.Unparen(c.Args[0]).(*ast.CallExpr)
		return ok && len(arg.Args) == 1 && h.t.info.Types[arg.Fun].IsType() &&
			byteSlice(h.t.info.TypeOf(arg)) && h.text(arg.Args[0])
	}
	if len(c.Args) < 2 || !isPkgFunc(h.t.info, c, "fmt", "Fprintf") || h.variable(c.Args[0]) != h.writer {
		return false
	}
	for _, a := range c.Args[1:] {
		if !h.text(a) {
			return false
		}
	}
	return true
}

// Header.Set and http.Error write only to the response. In particular,
// http.Error does not imply that the client receives that status (a write
// may already have committed a response), and it ignores the write error.
func (h *sysHTTPHandler) output(c *ast.CallExpr, nonnil types.Object) bool {
	if header, ok := h.method(c, "Set").(*ast.CallExpr); ok {
		return len(c.Args) == 2 && h.variable(h.method(header, "Header")) == h.writer &&
			h.text(c.Args[0]) && h.text(c.Args[1])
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

func (h *sysHTTPHandler) assign(s *ast.AssignStmt) bool {
	if len(s.Lhs) != 2 || len(s.Rhs) != 1 {
		return false
	}
	n, _ := ast.Unparen(s.Lhs[0]).(*ast.Ident)
	err, _ := ast.Unparen(s.Lhs[1]).(*ast.Ident)
	c, ok := ast.Unparen(s.Rhs[0]).(*ast.CallExpr)
	if n == nil || n.Name != "_" || err == nil || !ok || !h.write(c) {
		return false
	}
	if err.Name == "_" {
		return true
	}
	// A fresh name on each write keeps the non-nil guard valid inside
	// its branch. In particular, no assignment to a captured variable.
	obj := h.t.info.Defs[err]
	if s.Tok != token.DEFINE || obj == nil {
		return false
	}
	h.writes[obj] = h.choice(c)
	return true
}

func (h *sysHTTPHandler) branch(s *ast.IfStmt) bool {
	test, ok := ast.Unparen(s.Cond).(*ast.BinaryExpr)
	other, _ := s.Else.(*ast.BlockStmt)
	if !ok || s.Init != nil || s.Else != nil && other == nil || !isNil(h.t.info, test.Y) {
		return false
	}
	err := h.variable(test.X)
	cond, ok := h.writes[err]
	if !ok || test.Op != token.EQL && test.Op != token.NEQ {
		return false
	}
	var yes, no types.Object = err, nil
	if test.Op == token.EQL {
		cond = "(.not " + cond + ")"
		yes, no = no, yes
	}
	otherwise := h.newLabel()
	h.jz(test, cond, otherwise)
	h.body(s.Body, yes)
	if other == nil {
		h.setLabel(otherwise)
		return true
	}
	end := h.newLabel()
	h.jmp(s, end)
	h.setLabel(otherwise)
	h.body(other, no)
	h.setLabel(end)
	return true
}

func (h *sysHTTPHandler) body(block *ast.BlockStmt, nonnil types.Object) {
	for _, st := range block.List {
		switch s := st.(type) {
		case *ast.EmptyStmt:
			continue
		case *ast.ReturnStmt:
			h.jmp(s, h.done)
			continue
		case *ast.ExprStmt:
			if c, ok := ast.Unparen(s.X).(*ast.CallExpr); ok && (h.output(c, nonnil) || h.write(c)) {
				continue
			}
		case *ast.AssignStmt:
			if h.assign(s) {
				continue
			}
		case *ast.IfStmt:
			if h.branch(s) {
				continue
			}
		}
		h.errorf(st, "this HTTP handler statement (only the server's writer, constant Header().Set, Write, fmt.Fprintf or http.Error, a local write error tested against nil, and return)")
	}
}
