package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"strings"
)

// The order of evaluation in a concurrent program.
//
// Go orders the calls, the receives and the atomic operations of a statement,
// and not the reads of variables between them: in y, z := c.n, f() the read of
// c.n can come before or after the call, and the Go compiler often makes the
// call first. The model has one order. So a statement that reads shared memory
// and also has one of these is an error, except where Go has an order: an
// operand is computed before its own call or receive, and the left side of &&
// and || before the right side.
//
// The same is true of an index that can panic: in xs[i] + n.Add(1) the Go
// compiler often makes the Add first, and the model would panic without it
// (issue #1225). The two orders are the same only if the operation changes
// nothing and does not wait: n.Load() and ctx.Err().

// sysEffects says what an expression does: a read of shared memory that is not
// atomic, and an operation that Go puts in an order: a call of a function of
// the system, a receive, an atomic operation, ctx.Err() or context.WithCancel.
// change is an op that can change something or wait, and panics is an index
// that can be out of range.
type sysEffects struct{ read, op, change, panics bool }

func (a sysEffects) or(b sysEffects) sysEffects {
	return sysEffects{a.read || b.read, a.op || b.op, a.change || b.change, a.panics || b.panics}
}

// sysOrder checks one statement.
type sysOrder struct {
	sf       *sysFunc
	bad      bool // a read and an op with no order
	badPanic bool // an index that can panic and a change with no order
}

// orderCheck checks the expressions of a statement, without the statements in
// it: they get a check of their own.
func (sf *sysFunc) orderCheck(s ast.Stmt) {
	o := &sysOrder{sf: sf}
	sf.dry = true
	defer func() { sf.dry = false }()
	switch s := s.(type) {
	case *ast.DeclStmt:
		for _, sp := range s.Decl.(*ast.GenDecl).Specs {
			if vs, ok := sp.(*ast.ValueSpec); ok {
				o.all(vs.Values)
			}
		}
	case *ast.AssignStmt:
		var parts []sysEffects
		for _, l := range s.Lhs {
			if s.Tok == token.DEFINE || s.Tok == token.ASSIGN {
				parts = append(parts, o.place(l))
			} else {
				parts = append(parts, o.expr(l)) // x += e reads x
			}
		}
		for _, r := range s.Rhs {
			parts = append(parts, o.expr(r))
		}
		o.join(parts...)
	case *ast.IncDecStmt:
		o.expr(s.X)
	case *ast.SendStmt:
		o.join(o.expr(s.Chan), o.expr(s.Value))
	case *ast.ExprStmt:
		o.expr(s.X)
	case *ast.GoStmt:
		o.expr(s.Call)
	case *ast.DeferStmt:
		o.expr(s.Call)
	case *ast.ReturnStmt:
		o.all(s.Results)
	case *ast.SelectStmt:
		// The channels and the values of all the cases. selectStmt checks the
		// targets.
		var parts []sysEffects
		for _, c := range s.Body.List {
			var recv ast.Expr
			switch comm := c.(*ast.CommClause).Comm.(type) {
			case *ast.SendStmt:
				parts = append(parts, o.expr(comm.Chan), o.expr(comm.Value))
			case *ast.ExprStmt:
				recv = comm.X
			case *ast.AssignStmt:
				recv = comm.Rhs[0]
			}
			if u, ok := ast.Unparen(recv).(*ast.UnaryExpr); ok {
				parts = append(parts, o.expr(u.X))
			}
		}
		o.join(parts...)
	case *ast.IfStmt:
		o.expr(s.Cond)
	case *ast.SwitchStmt:
		// Go computes the value first, and then one case after the other.
		o.expr(s.Tag)
		for _, c := range s.Body.List {
			for _, e := range c.(*ast.CaseClause).List {
				o.expr(e)
			}
		}
	case *ast.ForStmt:
		if s.Cond != nil {
			o.expr(s.Cond)
		}
	case *ast.RangeStmt:
		o.expr(s.X)
	}
	if o.bad {
		sf.errorf(s, "a read of shared memory in a statement that also has a call, a receive or an atomic operation (Go does not say which one is first: give one of them to a variable in a statement of its own)")
	}
	if o.badPanic {
		what := "an index that can be out of range"
		if sf.t.sysNilPtr {
			what += " or a pointer that can be nil"
		}
		sf.errorf(s, what+" in a statement that also has a call, a receive or an atomic operation (Go does not say which one is first: give one of them to a variable in a statement of its own)")
	}
}

// join gives the effects of parts that Go computes in no fixed order.
func (o *sysOrder) join(parts ...sysEffects) sysEffects {
	var out sysEffects
	for _, p := range parts {
		if out.read && p.op || out.op && p.read {
			o.bad = true
		}
		if out.panics && p.change || out.change && p.panics {
			o.badPanic = true
		}
		out = out.or(p)
	}
	return out
}

func (o *sysOrder) all(list []ast.Expr) sysEffects {
	var parts []sysEffects
	for _, e := range list {
		parts = append(parts, o.expr(e))
	}
	return o.join(parts...)
}

func (o *sysOrder) expr(e ast.Expr) sysEffects {
	sf := o.sf
	if e == nil {
		return sysEffects{}
	}
	if tv := sf.t.info.Types[e]; tv.Value != nil || tv.IsType() || tv.IsNil() {
		return sysEffects{}
	}
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		obj := sf.t.info.Uses[e]
		_, known := sf.locals[obj]
		return sysEffects{read: known && sf.isCell(obj) && !sysAtomic(obj.Type())}
	case *ast.SelectorExpr:
		if _, ft, kind, ok := sf.field(e); ok {
			return o.entry(e, sysEffects{read: kind == "cell" && !sysAtomic(ft), panics: sf.derefs(e)})
		}
		return o.expr(e.X)
	case *ast.StarExpr:
		return o.join(o.expr(e.X), sysEffects{read: true})
	case *ast.UnaryExpr:
		switch e.Op {
		case token.AND:
			x := o.place(e.X)
			x.panics = x.panics || sf.derefs(e.X)
			return x
		case token.ARROW:
			x := o.expr(e.X)
			x.op, x.change = true, true
			return x
		}
		return o.expr(e.X)
	case *ast.BinaryExpr:
		x, y := o.expr(e.X), o.expr(e.Y)
		if e.Op == token.LAND || e.Op == token.LOR {
			return x.or(y)
		}
		return o.join(x, y)
	case *ast.IndexExpr:
		x := o.join(o.expr(e.X), o.expr(e.Index))
		x.panics = x.panics || o.indexPanics(e)
		return x
	case *ast.SliceExpr:
		x := o.join(o.expr(e.X), o.expr(e.Low), o.expr(e.High), o.expr(e.Max))
		x.panics = true
		return x
	case *ast.CompositeLit:
		_, isMap := sf.t.info.TypeOf(e).Underlying().(*types.Map)
		var parts []sysEffects
		for _, el := range e.Elts {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				if isMap {
					parts = append(parts, o.expr(kv.Key))
				}
				el = kv.Value
			}
			parts = append(parts, o.expr(el))
		}
		return o.join(parts...)
	case *ast.CallExpr:
		var parts []sysEffects
		if sel, ok := ast.Unparen(e.Fun).(*ast.SelectorExpr); ok && sf.t.info.Selections[sel] != nil {
			ty := sf.t.info.TypeOf(sel.X)
			if types.IsInterface(ty) {
				parts = append(parts, o.expr(sel.X)) // the value of ctx is read
			} else {
				recv := o.place(sel.X)
				if sf.t.valueRecv(sf.callee(e)) != nil {
					// Go reads the whole value for the copy.
					recv = o.expr(sel.X)
					if _, _, shared := sf.tupleOf(sel.X); shared {
						recv.read = true
					}
				}
				if _, ok := ty.Underlying().(*types.Pointer); ok && sf.t.valueRecv(sf.callee(e)) == nil {
					// Go reads the pointer, and can do so after the calls in the
					// arguments: l.Print(f()) if f changes l.
					// This is the type of sel.X, and not of an embedded pointer that a
					// promoted method reads: such a call is an error in another place.
					recv = o.expr(sel.X)
				}
				recv.panics = recv.panics || sf.derefs(sel.X) ||
					sf.t.sysNilPtr && len(sf.t.info.Selections[sel].Index()) > 1 && sf.throughPointer(sel.X) != nil
				parts = append(parts, recv)
			}
		}
		out := o.join(append(parts, o.all(e.Args))...)
		fn := sf.t.callee(e)
		if sf.callee(e) != nil || fn != nil && fn.Pkg() != nil && fn.Pkg().Path() == "sync/atomic" {
			out.op = true
			out.change = out.change || sf.callee(e) != nil || !strings.HasPrefix(fn.Name(), "Load")
		}
		if _, name := sf.contextMethod(e); name == "Err" {
			out.op = true
		}
		if _, ok := sf.t.afterFunc(e); ok {
			out.op, out.change = true, true // the function can run at once
		}
		if sf.isDirCall(e) != nil {
			out.panics = true // for a nil interface
		}
		if sf.contextFunc(e) == "WithCancel" {
			out.op, out.change = true, true
		}
		return out
	}
	return sysEffects{}
}

// entry adds the effects of m[k] to those of m[k].f.
func (o *sysOrder) entry(e ast.Expr, x sysEffects) sysEffects {
	if ix := o.sf.entryRoot(e); ix != nil {
		return o.expr(ix).or(x) // Go needs the pointer first
	}
	return x
}

// indexPanics says that x[i] can be out of range: not for a map, and not for
// an array with a constant index, which the compiler checks.
func (o *sysOrder) indexPanics(e *ast.IndexExpr) bool {
	switch o.sf.t.info.TypeOf(e.X).Underlying().(type) {
	case *types.Map:
		return false
	case *types.Array:
		return o.sf.t.info.Types[e.Index].Value == nil
	}
	return true
}

// place gives the effects of an expression that an assignment writes, or whose
// address the program takes: the place itself is not read. An assignment checks
// the index of its target after it computes the values, and so does the model.
func (o *sysOrder) place(e ast.Expr) sysEffects {
	sf := o.sf
	switch e := ast.Unparen(e).(type) {
	case *ast.SelectorExpr:
		if _, _, _, ok := sf.field(e); ok {
			return o.entry(e, sysEffects{})
		}
		return o.place(e.X)
	case *ast.StarExpr:
		return o.expr(e.X)
	case *ast.IndexExpr:
		if _, ok := sf.t.info.TypeOf(e.X).Underlying().(*types.Array); ok {
			return o.join(o.place(e.X), o.expr(e.Index))
		}
		// The slice or the map is a value that Go reads.
		return o.join(o.expr(e.X), o.expr(e.Index))
	case *ast.CompositeLit, *ast.CallExpr:
		return o.expr(e)
	}
	return sysEffects{}
}
