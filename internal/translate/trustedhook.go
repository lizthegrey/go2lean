package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// Code of the program that net/http calls for a request (issues #1681 and #1686). The dial function of
// an http.Transport runs in a goroutine that goes on after a timeout, and the RoundTrip of a type of the
// program can start one. So a function or a value of the program in a field of one of these types counts
// as code that can run after the trusted function returned.

// Its memory counts as written later where it goes into the field, so it does not matter how the body,
// or another function, then uses the client.

// hookTypes are the types of the library with fields for code that can run after a call returned.
var hookTypes = []string{"net/http.Server", "net/http.Transport", "net/http/httptrace.ClientTrace", "net.Dialer", "net.Resolver", "net.ListenConfig", "crypto/tls.Config"}

// hookField tells if v is a field of a struct of the library, also of a type of the program with the
// same fields (type C http.Client), and if it is one of hookTypes.
func (t *translator) hookField(v *types.Var) (ok, later bool) {
	if v == nil || !v.IsField() || v.Pkg() == nil || t.ofProgram(v.Pkg()) || t.otherModule(v.Pkg()) {
		return false, false
	}
	for _, name := range hookTypes {
		i := strings.LastIndex(name, ".")
		if name[:i] != v.Pkg().Path() {
			continue
		}
		if o := v.Pkg().Scope().Lookup(name[i+1:]); o != nil {
			st, isStruct := o.Type().Underlying().(*types.Struct)
			later = later || isStruct && slices.Contains(slices.Collect(st.Fields()), v)
		}
	}
	return true, later
}

// findHooks adds the values that n puts in a field of a struct of the library to the late code.
func (b *bodyFlow) findHooks(n ast.Node) {
	info := b.t.info
	switch n := n.(type) {
	case *ast.CompositeLit:
		ty := b.t.typeOf(n)
		if ty == nil {
			return
		}
		st, ok := ty.Underlying().(*types.Struct)
		if p, isPtr := ty.Underlying().(*types.Pointer); isPtr { // []*T{{…}}
			st, ok = p.Elem().Underlying().(*types.Struct)
		}
		if !ok {
			return
		}
		for i, el := range n.Elts {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				v, _ := info.Uses[kv.Key.(*ast.Ident)].(*types.Var)
				b.hook(v, kv.Value)
			} else {
				b.hook(st.Field(i), el)
			}
		}
	case *ast.AssignStmt:
		for i, l := range n.Lhs {
			sel, ok := ast.Unparen(l).(*ast.SelectorExpr)
			if !ok {
				continue
			}
			v, _ := info.Uses[sel.Sel].(*types.Var)
			if len(n.Lhs) == len(n.Rhs) {
				b.hook(v, n.Rhs[i])
			} else {
				b.hook(v, n.Rhs[0])
			}
		}
	}
}

// hook adds the value e of the field v to the late code, if it has code of the program that can run
// later. The library calls the code in another type than hookTypes before it returns, as an http.Client
// its Transport, so that counts only if it has late code itself.
func (b *bodyFlow) hook(v *types.Var, e ast.Expr) {
	t := b.t
	ok, later := t.hookField(v)
	ty := t.typeOf(e)
	if !ok || ty == nil || isNil(t.info, e) || !holdsCode(ty) && !t.holdsInterface(ty) && !t.holdsProgramType(ty) {
		return
	}
	own := false
	switch x := ast.Unparen(e).(type) {
	case *ast.FuncLit:
		if !later {
			return
		}
		// Its writes are late. It is no reason to take another function for late.
		b.late = append(b.late, lateCode{from: e.Pos(), to: e.End(), own: true})
		return
	case *ast.UnaryExpr:
		if lit, ok := ast.Unparen(x.X).(*ast.CompositeLit); ok && x.Op == token.AND && t.ofLibraryType(t.typeOf(lit)) {
			return // its own fields count
		}
	case *ast.SelectorExpr:
		// http.DefaultTransport, http.ProxyFromEnvironment and (&net.Dialer{}).DialContext
		if o := t.info.Uses[x.Sel]; o != nil && o.Pkg() != nil && t.info.Selections[x] == nil && !t.ofProgram(o.Pkg()) {
			return
		}
		if s := t.info.Selections[x]; s != nil && s.Kind() == types.MethodVal && t.ofLibraryType(s.Recv()) && !types.IsInterface(s.Recv()) {
			return
		}
	case *ast.CallExpr:
		if fn := t.callee(x); fn != nil && t.isStd(fn) {
			// sync.OnceFunc(f) runs f, and http.ProxyURL(u) has no code of the program.
			code := slices.DeleteFunc(slices.Clone(recvArgs(t, x)), func(a ast.Expr) bool {
				ty := t.typeOf(a)
				return isNil(t.info, a) || !holdsCode(ty) && !t.holdsInterface(ty) && !t.holdsProgramType(ty)
			})
			if len(code) == 0 {
				return
			}
			own = !slices.ContainsFunc(code, func(a ast.Expr) bool { _, lit := ast.Unparen(a).(*ast.FuncLit); return !lit })
		}
	}
	if !later && !t.lateValue(ty) {
		return
	}
	b.late = append(b.late, lateCode{from: e.Pos(), to: e.End(), own: own})
	if b.hooks == nil {
		b.hooks = map[ast.Expr]bool{}
	}
	b.hooks[e] = true
}

// ofLibraryType tells if ty is a type of the standard library, or a pointer to one.
func (t *translator) ofLibraryType(ty types.Type) bool {
	if p, ok := types.Unalias(ty).(*types.Pointer); ok {
		ty = p.Elem()
	}
	n, ok := types.Unalias(ty).(*types.Named)
	return ok && n.Obj().Pkg() != nil && !t.ofProgram(n.Obj().Pkg()) && !t.otherModule(n.Obj().Pkg())
}

// lateValue tells if a method of a value of the type can have late code. While findLateFuncs looks for
// these, each value of the program can.
func (t *translator) lateValue(ty types.Type) (late bool) {
	if t.lateFuncs == nil {
		t.findLateFuncs()
	}
	if t.findingLate {
		return true
	}
	t.dynMethods(ty, func(m *types.Func) { late = late || t.runsLateFunc(m) })
	typesIn(ty, func(ty types.Type) {
		if i, ok := ty.Underlying().(*types.Interface); ok {
			late = late || i.NumMethods() == 0 && t.anyLate()
			for m := range i.Methods() {
				late = late || slices.ContainsFunc(t.namedMethods(m.Name()), t.runsLateFunc)
			}
		}
	})
	return late
}

// holdsProgramType tells if the type has a type of the program with methods in it.
func (t *translator) holdsProgramType(ty types.Type) (holds bool) {
	typesIn(ty, func(ty types.Type) {
		if n, ok := ty.(*types.Named); ok && t.ofProgram(n.Obj().Pkg()) {
			holds = true
		}
	})
	return holds
}

// lateMethod tells if fn is a method of an interface of the library, and a method of the program with
// its name has late code: rt.RoundTrip(r) for an http.RoundTripper.
func (b *bodyFlow) lateMethod(fn *types.Func) bool {
	t := b.t
	if recv := typeOfRecv(fn); recv == nil || !types.IsInterface(recv) {
		return false
	}
	if t.lateFuncs == nil {
		t.findLateFuncs()
	}
	return !t.findingLate && slices.ContainsFunc(t.namedMethods(fn.Name()), t.runsLateFunc)
}

// inHook tells if v is a variable of a function literal that hook found, and only the library can have
// its memory outside of the literal: the library gives the parameters, and gets the results. The
// literal must not send v on a channel, and must not give it to other code of the program. An
// assignment of v to a variable from outside is a late write of that variable.
func (b *bodyFlow) inHook(v *types.Var) bool {
	i := slices.IndexFunc(b.late, func(l lateCode) bool { return l.own && !l.store && l.from <= v.Pos() && v.Pos() < l.to })
	if i < 0 {
		return false
	}
	for _, id := range b.uses[v] {
		for n := ast.Node(id); n != nil && n.Pos() >= b.late[i].from && n.End() <= b.late[i].to; n = b.parent[n] {
			switch n := n.(type) {
			case *ast.SendStmt, *ast.GoStmt:
				return false
			case *ast.CallExpr:
				if fn := b.t.callee(n); !b.t.info.Types[n.Fun].IsType() && !b.t.info.Types[n.Fun].IsBuiltin() && (fn == nil || b.t.ofProgram(fn.Pkg())) {
					return false
				}
			}
		}
	}
	return true
}
