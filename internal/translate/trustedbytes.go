package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// onlyAddress tells if the code only reads the address e as a number, in a function that makes
// no pointer from a number: uintptr(unsafe.Pointer(e)). Another function cannot make one from
// it either (forges).
func (t *translator) onlyAddress(e ast.Expr, b *bodyFlow) bool {
	conversion := func(e ast.Expr) *ast.CallExpr {
		n := b.parent[e]
		for {
			p, ok := n.(*ast.ParenExpr)
			if !ok {
				break
			}
			n = b.parent[p]
		}
		c, ok := n.(*ast.CallExpr)
		if !ok || !t.info.Types[c.Fun].IsType() {
			return nil
		}
		return c
	}
	p := conversion(e)
	if p == nil || !isUnsafePointer(t.typeOf(p)) {
		return false
	}
	if u := conversion(p); u == nil || !isUintptr(t.typeOf(u)) {
		return false
	}
	makes := false
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		makes = makes || ok && len(c.Args) == 1 && t.info.Types[c.Fun].IsType() && isUnsafePointer(t.typeOf(c)) && isUintptr(t.typeOf(c.Args[0]))
		return !makes
	})
	return !makes
}

// onlyReadsBytes tells if the code only reads numbers through the pointer e, also at an offset
// and with another type: *(*uint64)(unsafe.Add(unsafe.Pointer(e), i)).
func (t *translator) onlyReadsBytes(e ast.Expr, b *bodyFlow, seen map[*types.Var]bool) bool {
	if t.readsOnlyNumbers(e, b.fd.Body, b.parent) {
		return true
	}
	switch p := b.parent[e].(type) {
	case *ast.ParenExpr:
		return t.onlyReadsBytes(p, b, seen)
	case *ast.CallExpr:
		if t.isUnsafeCall(p, "Add") && p.Args[0] == e {
			return t.onlyReadsBytes(p, b, seen)
		}
		if t.info.Types[p.Fun].IsType() {
			_, ptr := t.typeOf(p).Underlying().(*types.Pointer)
			return (ptr || isUnsafePointer(t.typeOf(p))) && t.onlyReadsBytes(p, b, seen)
		}
	case *ast.AssignStmt:
		if slices.Contains(p.Lhs, e) {
			return p.Tok == token.ASSIGN // the variable gets another value
		}
		i := slices.Index(p.Rhs, e)
		if i < 0 || len(p.Lhs) != len(p.Rhs) {
			return false
		}
		id, ok := p.Lhs[i].(*ast.Ident)
		if !ok {
			return false
		}
		v, ok := t.info.ObjectOf(id).(*types.Var)
		if !ok || isGlobalVar(v) || b.results[v] || b.litResults[v] {
			return false
		}
		if seen[v] {
			return true
		}
		seen[v] = true
		return !slices.ContainsFunc(b.uses[v], func(id *ast.Ident) bool { return !t.onlyReadsBytes(id, b, seen) })
	}
	return false
}

// findTextBytes finds each function of the package that can give the bytes of a string, which
// unsafe.StringData made, in a result (textBytes), and each place that has such bytes and can
// write them, or loses them to code that can (textWrites).
func (t *translator) findTextBytes() {
	t.textWrites = map[ast.Expr]bool{}
	t.textBytes = map[*types.Func]bool{}
	gives := func(fn *types.Func) bool {
		fn = fn.Origin()
		if fn.Pkg() == t.pkg {
			return t.textBytes[fn]
		}
		return fn.Pkg() != nil && t.isDep(fn.Pkg()) && t.depFactsOf(fn.Pkg()).textBytes[funcKey(fn)]
	}
	// called tells if a use of fn can give the bytes: fn can be a method of an interface.
	called := func(fn *types.Func) bool {
		if recv := fn.Type().(*types.Signature).Recv(); recv != nil && types.IsInterface(recv.Type()) {
			return slices.ContainsFunc(t.namedMethods(fn.Name()), gives)
		}
		return gives(fn)
	}
	data := func(id *ast.Ident) bool {
		b, ok := t.info.Uses[id].(*types.Builtin)
		return ok && b.Name() == "StringData"
	}
	for changed := true; changed; {
		changed = false
		t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
			if fd.Body == nil {
				return
			}
			var b *bodyFlow
			calls := map[*ast.Ident]bool{}
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				switch n := n.(type) {
				case *ast.CallExpr:
					id := identOf(n.Fun)
					if f := t.callee(n); id == nil || !data(id) && (f == nil || !called(f)) {
						return true
					}
					calls[id] = true
					if b == nil {
						b = t.newBodyFlow(fd)
					}
					// memory gives usedLost for unsafe.Slice(p, n), since the slice can be longer
					// than what p points to. Here the slice itself is what matters.
					var e ast.Expr = n
					if up, ok := b.parent[n].(*ast.CallExpr); ok && t.isUnsafeCall(up, "Slice") && up.Args[0] == e {
						e = up
					}
					if t.onlyAddress(n, b) || t.onlyReadsBytes(n, b, map[*types.Var]bool{}) {
						return true
					}
					use := b.memory(e, flowState{shared: true, other: true})
					if use&(usedLost|usedLater|usedAway|usedAppend|usedCalls|usedDynamic|usedGiven) != 0 {
						t.textWrites[n] = true
					}
					if use&(usedResult|usedHidden|usedRetyped) != 0 && !t.textBytes[fn] {
						t.textBytes[fn], changed = true, true
					}
				case *ast.Ident:
					if f, ok := t.info.Uses[n].(*types.Func); !calls[n] && (data(n) || ok && called(f)) {
						t.textWrites[n] = true // a function value: go2lean does not follow what it gives
					}
				}
				return true
			})
		})
	}
	if fd := t.varCode(); fd != nil {
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok {
				if f, isFunc := t.info.Uses[id].(*types.Func); data(id) || isFunc && called(f) {
					t.textWrites[id] = true
				}
			}
			return true
		})
	}
}
