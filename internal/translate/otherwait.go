package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// Waits in the functions of another module that a //lean:trusted function calls (issue #1183).
//
// No model has the code of another module, but a trusted function can call it. go2lean reads the
// bodies there, and asks for less than in the program: only what hands memory from one goroutine to
// another by its purpose counts. That is a channel, a Wait, a context, and a mutex or an atomic that
// the caller itself gives. A mutex, a sync.Once or an atomic in the data of the other module does not
// count: many modules have a cache or a logger with one, and a rule that counts them refused 12 of 22
// usual wrappers. That no concurrency with the data of another module hands
// memory of the program over is in the trust base (docs/trust.md), and this is a help: it finds the
// plain forms.

// otherCalls gives the functions of other modules that the node n names. If that is a method of an
// interface of the program or of another module, these are the methods of the types of other modules
// with the name.
func (t *translator) otherCalls(n ast.Node) (out []*types.Func) {
	id, ok := n.(*ast.Ident)
	if !ok {
		return nil
	}
	fn, ok := t.info.Uses[id].(*types.Func)
	if !ok || !t.hasCode(fn.Pkg()) {
		return nil
	}
	if r := fn.Signature().Recv(); r == nil || !types.IsInterface(r.Type()) {
		if t.otherModule(fn.Pkg()) {
			return []*types.Func{fn.Origin()}
		}
		return nil
	}
	for _, p := range t.codeImports() {
		if !t.otherModule(p) {
			continue
		}
		for _, name := range p.Scope().Names() {
			if ty, ok := types.Unalias(p.Scope().Lookup(name).Type()).(*types.Named); ok && !types.IsInterface(ty) {
				for m := range ty.Methods() {
					if m.Name() == fn.Name() {
						out = append(out, m)
					}
				}
			}
		}
	}
	return out
}

// waitsGiven is acquiresGiven for a function of another module, and for the functions that it calls.
func (t *translator) waitsGiven(fn *types.Func) acquireFrom {
	fn = fn.Origin()
	if fn.Pkg() != t.pkg {
		from, known := t.depFactsOf(fn.Pkg()).waitsGiven[funcKey(fn)]
		if !known {
			return fromOther
		}
		return from
	}
	if t.waitGiven == nil {
		t.waitGiven = map[*types.Func]acquireFrom{}
		t.flowGiven(t.waitGiven, true)
	}
	return t.waitGiven[fn]
}

// takesWait tells if the body takes something to wait for out of a package-level variable: it can give
// that to other code in any way, as with canWait.
func (t *translator) takesWait(fd *ast.FuncDecl) (found bool) {
	var stack []ast.Node
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		if id, ok := n.(*ast.Ident); ok && !found {
			if v, ok := t.info.Uses[id].(*types.Var); ok && !v.IsField() && isGlobalVar(v) {
				place, _ := t.wholePlace(stack)
				found = t.holdsWait(t.typeOf(place), map[types.Type]bool{})
			}
		}
		return true
	})
	return found
}

// holdsWait tells if a value of the type has something in it whose purpose is to wait for another
// goroutine, other than in an interface or a function. A reflect.Value can have a channel.
func (t *translator) holdsWait(ty types.Type, seen map[types.Type]bool) bool {
	ty = types.Unalias(ty)
	if ty == nil || seen[ty] {
		return false
	}
	seen[ty] = true
	if n, ok := ty.(*types.Named); ok {
		if path, name, _ := sysNamed(ty); path == "reflect" && name == "Value" || isWait(ty) {
			return true
		}
		if !t.hasCode(n.Obj().Pkg()) {
			return false
		}
	}
	switch u := ty.Underlying().(type) {
	case *types.Chan:
		return true
	case *types.Pointer:
		return t.holdsWait(u.Elem(), seen)
	case *types.Slice:
		return t.holdsWait(u.Elem(), seen)
	case *types.Array:
		return t.holdsWait(u.Elem(), seen)
	case *types.Map:
		return t.holdsWait(u.Key(), seen) || t.holdsWait(u.Elem(), seen)
	case *types.Struct:
		for f := range u.Fields() {
			if t.holdsWait(f.Type(), seen) {
				return true
			}
		}
	case *types.Tuple:
		for v := range u.Variables() {
			if t.holdsWait(v.Type(), seen) {
				return true
			}
		}
	}
	return false
}

// isComposite tells if e is T{...} or &T{...}.
func isComposite(e ast.Expr) bool {
	if u, ok := ast.Unparen(e).(*ast.UnaryExpr); ok && u.Op == token.AND {
		e = u.X
	}
	_, ok := ast.Unparen(e).(*ast.CompositeLit)
	return ok
}

// runsStored tells if the body uses a package-level variable that can have a function in it, of a
// package with a function value that can wait: the variable can have that one.
func (t *translator) runsStored(fd *ast.FuncDecl) (found bool) {
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && !found {
			v, ok := t.info.Uses[id].(*types.Var)
			if ok && !v.IsField() && isGlobalVar(v) && t.hasCode(v.Pkg()) && t.holdsFunc(v.Type(), map[types.Type]bool{}) {
				found = v.Pkg() == t.pkg && t.storesWait() || v.Pkg() != t.pkg && t.depFactsOf(v.Pkg()).storesWait
			}
		}
		return !found
	})
	return found
}

// storesWait tells if the package has a function as a value that can wait for something that it did not
// make itself: a literal, other than one that runs where it is, or a function by its name. It also
// counts what the variables of the package get from such a package of another one.
func (t *translator) storesWait() bool {
	if t.waitStored != nil {
		return *t.waitStored
	}
	t.waitStored = new(bool)
	for fn := range t.valueNames() {
		if !t.hasCode(fn.Pkg()) {
			continue
		}
		from := t.waitsGiven(fn)
		if from == fromOther || from == fromCaller && fn.Signature().Recv() != nil {
			*t.waitStored = true
			return true
		}
	}
	found := false
	runs := map[*ast.FuncLit]bool{} // the literals that run where they are
	for _, f := range t.files {
		for _, d := range f.Decls {
			_, global := d.(*ast.GenDecl)
			ast.Inspect(d, func(n ast.Node) bool {
				switch n := n.(type) {
				case *ast.CallExpr:
					if lit, ok := ast.Unparen(n.Fun).(*ast.FuncLit); ok {
						runs[lit] = true
					}
					// The library calls the function, and keeps it only if it gives one back.
					fn := t.callee(n)
					if fn != nil && !t.hasCode(fn.Pkg()) && !t.holdsFunc(fn.Signature().Results(), map[types.Type]bool{}) {
						for i, a := range n.Args {
							ps := fn.Signature().Params() // an any keeps it, as in a sync.Map
							if lit, ok := ast.Unparen(a).(*ast.FuncLit); ok && i < ps.Len() && isFuncType(ps.At(i).Type().Underlying()) {
								runs[lit] = true
							}
						}
					}
				case *ast.Ident:
					fn, ok := t.info.Uses[n].(*types.Func)
					if global && ok && fn.Pkg() != t.pkg && t.hasCode(fn.Pkg()) {
						found = found || t.depFactsOf(fn.Pkg()).storesWait || t.waitsGiven(fn) == fromOther
					}
				case *ast.FuncLit:
					found = found || !runs[n] && t.litWaits(n)
				}
				return !found
			})
		}
	}
	*t.waitStored = found
	return found
}

// litWaits tells if the literal can wait for something that it did not make itself.
func (t *translator) litWaits(lit *ast.FuncLit) bool {
	found := t.acquiresHere(t.litCode([]*ast.FuncLit{lit}), true, true) >= fromCaller
	var stack []ast.Node
	ast.Inspect(lit, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		if id, ok := n.(*ast.Ident); ok && !found {
			if v, ok := t.info.Uses[id].(*types.Var); ok && !v.IsField() && (v.Pos() < lit.Pos() || v.Pos() >= lit.End()) {
				place, _ := t.wholePlace(stack)
				found = isWait(t.typeOf(place)) // what it gives to a function counts there
			}
		}
		if !found {
			for _, g := range append(slices.Clone(t.calledBy(n)), t.otherCalls(n)...) {
				found = found || t.hasCode(g.Pkg()) && g.Name() != "Lock" && t.waitsGiven(g) >= fromCaller
			}
		}
		return true
	})
	return found
}

// isWait tells if the type is, or points to, something whose purpose is to wait for another goroutine.
func isWait(ty types.Type) bool {
	for {
		p, ok := types.Unalias(ty).(*types.Pointer)
		if !ok {
			break
		}
		ty = p.Elem()
	}
	switch path, name, _ := sysNamed(ty); path + "." + name {
	case "sync.WaitGroup", "sync.Cond", "context.Context", "io.PipeReader", "io.PipeWriter", "golang.org/x/sync/errgroup.Group":
		return true
	}
	return ty != nil && isChan(ty)
}

// holdsFunc tells if a value of the type can have a function in it.
func (t *translator) holdsFunc(ty types.Type, seen map[types.Type]bool) bool {
	ty = types.Unalias(ty)
	if ty == nil || seen[ty] {
		return false
	}
	seen[ty] = true
	if n, ok := ty.(*types.Named); ok && !t.hasCode(n.Obj().Pkg()) {
		if _, ok := n.Underlying().(*types.Signature); ok {
			return true
		}
		switch path, name, _ := sysNamed(ty); path + "." + name {
		case "sync.Map", "sync/atomic.Value", "container/list.List", "container/ring.Ring", "reflect.Value":
			return true
		}
		for a := range n.TypeArgs().Types() {
			if t.holdsFunc(a, seen) {
				return true
			}
		}
		return false
	}
	switch u := ty.Underlying().(type) {
	case *types.Signature:
		return true
	case *types.Interface:
		return u.NumMethods() == 0
	case *types.Pointer:
		return t.holdsFunc(u.Elem(), seen)
	case *types.Slice:
		return t.holdsFunc(u.Elem(), seen)
	case *types.Array:
		return t.holdsFunc(u.Elem(), seen)
	case *types.Map:
		return t.holdsFunc(u.Key(), seen) || t.holdsFunc(u.Elem(), seen)
	case *types.Chan:
		return t.holdsFunc(u.Elem(), seen)
	case *types.Struct:
		for f := range u.Fields() {
			if t.holdsFunc(f.Type(), seen) {
				return true
			}
		}
	case *types.Tuple:
		for v := range u.Variables() {
			if t.holdsFunc(v.Type(), seen) {
				return true
			}
		}
	}
	return false
}

// funcValue is a use of a function value with the type ty: from tells where its arguments come from.
type funcValue struct {
	ty   types.Type
	from acquireFrom
}

// funcValues gives the uses in the package that can run a function that the code has as a value: a call
// of a function value, and a call that gives one to other code, which can call it with what it gets.
func (t *translator) funcValues() (out []funcValue) {
	t.eachFunc(func(fd *ast.FuncDecl, _ *types.Func) {
		if fd.Body == nil {
			return
		}
		b := t.newBodyFlow(fd)
		b.fresh, b.otherCode = map[*types.Var]uint8{}, true
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			c, ok := n.(*ast.CallExpr)
			if !ok {
				return true
			}
			fn := t.callee(c)
			switch tv := t.info.Types[c.Fun]; {
			case tv.IsType() || tv.IsBuiltin() || fn != nil && fn.Pkg() == t.pkg:
			case fn == nil:
				out = append(out, funcValue{t.typeOf(c.Fun).Underlying(), b.syncOf(c.Args...)})
			default:
				from := b.syncOf(recvArgs(t, c)...)
				if t.hasCode(fn.Pkg()) {
					from = fromOther // also what the other package has
				}
				for _, a := range c.Args {
					if ty := t.typeOf(a).Underlying(); isFuncType(ty) {
						out = append(out, funcValue{ty, from})
					}
				}
			}
			return true
		})
	})
	return out
}

// isFuncName tells if the identifier names a function.
func (t *translator) isFuncName(id *ast.Ident) bool {
	_, ok := t.info.Uses[id].(*types.Func)
	return ok
}

// valueArgs tells where a function can get its arguments from if the code uses it as the value e. In a
// lexer with the loop st = st(lx), that is the caller of the loop.
func (b *bodyFlow) valueArgs(e ast.Expr, values []funcValue) acquireFrom {
	from := fromCaller
	if sel, ok := e.(*ast.SelectorExpr); ok {
		if s := b.t.info.Selections[sel]; s != nil && s.Kind() == types.MethodVal {
			from = max(from, b.syncIn(sel.X))
		}
	}
	ty := b.t.typeOf(e)
	for _, v := range values {
		if ty == nil || types.Identical(ty.Underlying(), v.ty) {
			from = max(from, v.from)
		}
	}
	return from
}

// waitsElsewhere gives the function of another module that the node n of the function self uses, if
// it can wait for something that the code around n did not make.
func (t *translator) waitsElsewhere(self *types.Func, n ast.Node) *types.Func {
	t.acquiresGiven(self)
	return t.otherWaits[n]
}

// otherWaitIn gives the function that waitsElsewhere gives for a node of fd, or nil.
func (t *translator) otherWaitIn(fd *ast.FuncDecl) (found *types.Func) {
	if fd == nil || fd.Body == nil {
		return nil
	}
	self := t.funcObj(fd)
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if found == nil && n != nil {
			found = t.waitsElsewhere(self, n)
		}
		return found == nil
	})
	return found
}

// ownLock tells if the use of the method fn of the library on m is a lock that the other module has in
// its data and lets go of in the same function, and not one that its caller gives. A function that
// returns with the lock, such as the Lock of a type of its own, makes what its caller sees change.
func (t *translator) ownLock(fd *ast.FuncDecl, fn *types.Func, m ast.Expr, params []*types.Var) bool {
	if _, guards := acquireFunc(fn); !guards && !(pathOf(fn) == "sync" && fn.Name() == "Get") {
		return false
	}
	path, _, _ := sysNamed(t.typeOf(m)) // and not of a struct with the lock in it
	if id, ok := ast.Unparen(m).(*ast.Ident); ok && (strings.HasPrefix(path, "sync") || types.IsInterface(t.typeOf(m))) && slices.ContainsFunc(params, func(v *types.Var) bool { return t.info.Uses[id] == v }) {
		return false
	}
	if pathOf(fn) != "sync" || !strings.HasSuffix(fn.Name(), "Lock") {
		return true
	}
	return unlocks(fd, m)
}

// unlocks tells if the body calls a method such as Unlock of m.
func unlocks(fd *ast.FuncDecl, m ast.Expr) (found bool) {
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if c, ok := n.(*ast.CallExpr); ok {
			sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
			found = found || ok && strings.HasSuffix(sel.Sel.Name, "Unlock") && types.ExprString(sel.X) == types.ExprString(m)
		}
		return true
	})
	return found
}
