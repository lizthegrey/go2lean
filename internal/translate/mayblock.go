package translate

import (
	"go/ast"
	"go/types"
)

// //lean:may_block (issue #1140) is for a function that can wait or loop
// without end. Its contract says: if the function returns, then the ensures
// lines are true. It has a loop with no //lean:decreases, or it calls a
// function that has the directive, or it is //lean:trusted.
//
// The model of such a loop has an unknown bound (Go2Lean.loopBound), and it
// stops with GoError.blocked after that number of turns. The error
// postcondition of the contract permits only that stop, so the proof still
// shows that the function does not panic. A proof does not know the bound, so
// it is for each bound; a Go run that returns makes a finite number of turns,
// and it is the run of the model for a bound that is large enough.
//
// Two things must be true for this. The model must reach a call that can
// block only if Go reaches it: a model of the library that calls a method or a
// callback on more values than Go does would be blocked for each bound where
// Go returns, and then the contract would be proved of nothing. And no model
// may turn the stop into a value (GoM.valueD does so for the text of an error).
// So a function with the directive can only be called by its name, and not
// through a function value, an interface or the library.
//
// Go must also not panic before a call that the model stops at. The language
// does not say if a call comes before an index, a division or a nil check of
// the same statement, and the compiler does xs[i:][0] = f() in another order
// than xs[i] = f(). So checkBlockOrder rejects a statement with both, unless
// one of them needs the result of the other.
//
// Each caller needs the directive too: without it, the contract of the caller
// would say that it returns. The proof of such a caller would fail, except with
// //lean:may_panic, whose error postcondition is True. The check is here so that
// the error is at the call.

const mayBlockDirective = "//lean:may_block"

// mayBlock tells if fn, a function of the package or of another package of
// the program, has //lean:may_block.
func (t *translator) mayBlock(fn *types.Func) bool {
	if fn == nil || fn.Pkg() == nil {
		return false
	}
	fn = fn.Origin()
	if fn.Pkg() == t.pkg {
		fd := t.declOf(fn)
		return fd != nil && docHas(fd.Doc, mayBlockDirective)
	}
	return t.isDep(fn.Pkg()) && t.depModelOf(fn).mayBlock[funcKey(fn)]
}

// mayBlockNames gives the functions of the package that have the directive,
// by funcKey, for the packages that use it (see depModel).
func (t *translator) mayBlockNames() map[string]bool {
	out := map[string]bool{}
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		if docHas(fd.Doc, mayBlockDirective) {
			out[funcKey(fn)] = true
		}
	})
	return out
}

// calledByLibrary are the methods that a function of the library can call on
// a value that it gets, so the calls have no place in the program.
func calledByLibrary(name string) bool {
	switch name {
	case "MarshalText", "UnmarshalText", "MarshalJSON", "UnmarshalJSON", "GoString", "Set", "ReadRune", "ReadFrom", "WriteTo":
		return true
	}
	return stdCalled[name]
}

// blockingImpl gives a method with the directive that a call of the interface
// method m can reach, or nil: one of the same name of a type of the package,
// also one that the type gets from an embedded field.
func (t *translator) blockingImpl(m *types.Func) *types.Func {
	scope := t.pkg.Scope()
	for _, n := range scope.Names() {
		tn, ok := scope.Lookup(n).(*types.TypeName)
		if !ok || types.IsInterface(tn.Type()) {
			continue
		}
		obj, _, _ := types.LookupFieldOrMethod(tn.Type(), true, t.pkg, m.Name())
		if fn, ok := obj.(*types.Func); ok && t.mayBlock(fn) {
			return fn
		}
	}
	return nil
}

// checkMayBlock checks the uses of functions with //lean:may_block in the
// function, and the directive of the function itself. recovers tells if the
// function goes on after a panic of its body.
func (f *funcCtx) checkMayBlock(recovers bool) {
	t, fd := f.t, f.fd
	if fd.Body == nil {
		return
	}
	has, trusted := docHas(fd.Doc, mayBlockDirective), docHas(fd.Doc, "//lean:trusted")
	if has {
		if t.rec[t.funcObj(fd)] != nil {
			t.unsupportedFix(fd, "recursion in a function with "+mayBlockDirective,
				"the proof of a recursive function shows with //lean:decreases that it ends, and "+mayBlockDirective+" says that it need not end (issue #1140)",
				"Move the loop or the call that can block into a function that is not recursive")
		}
		if recovers {
			t.unsupportedFix(fd, mayBlockDirective+" on a function that recovers a panic",
				"the model can wait at a call where Go panics first, and then says nothing about the values that the function gives back after it recovers (issue #1140)",
				"Recover the panic in another function, around code that does not block")
		}
		if docHas(fd.Doc, "//lean:on_panic") {
			t.errorf(fd.Pos(), "%s and //lean:on_panic on %s: the model can wait at a call where Go panics first, so it does not show that the condition is true at each panic. Use //lean:may_panic", mayBlockDirective, fd.Name.Name)
		}
		if f.sig.Recv() != nil && calledByLibrary(fd.Name.Name) {
			t.unsupportedFix(fd, mayBlockDirective+" on a method "+fd.Name.Name,
				"the standard library can call a method "+fd.Name.Name+" on a value that it gets, and its model can call it where Go does not, or use a value for a call that does not return (issue #1140)",
				"Give the method another name, or make each of its loops end")
		}
	}
	// call is the function that each call names, and stack the nodes above.
	var stack []ast.Node
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		fn, ok := t.info.Uses[id].(*types.Func)
		if !ok {
			return true
		}
		if sig, ok := fn.Type().(*types.Signature); ok && sig.Recv() != nil && types.IsInterface(sig.Recv().Type()) {
			if im := t.blockingImpl(fn); im != nil && !trusted {
				t.unsupportedFix(id, "a use of the interface method "+fn.Name()+", which can be a method with "+mayBlockDirective,
					"a call through an interface does not show that it can block (issue #1140): "+types.TypeString(im.Type().(*types.Signature).Recv().Type(), t.qualifier)+"."+im.Name()+" has the directive",
					"Call the method on a value of its own type")
			}
			return true
		}
		if !t.mayBlock(fn) {
			return true
		}
		f.canBlock = true
		if !has {
			t.errorf(id.Pos(), "%s has %s, so its contract does not say that it returns, and neither can that of %s: put %s in the doc comment of %s (its contract then says: if it returns, then …), or do not call %s",
				fn.Name(), mayBlockDirective, fd.Name.Name, mayBlockDirective, fd.Name.Name, fn.Name())
			return true
		}
		if trusted {
			return true // the body has no model
		}
		if why := t.blockingUse(stack, fn); why != "" {
			t.unsupportedFix(id, why+" a function with "+mayBlockDirective,
				"the model knows that "+fn.Name()+" can block only at a call by its name, in the body of a function with the directive (issue #1140)",
				"Call "+fn.Name()+" directly, as a part of a statement of "+fd.Name.Name)
		}
		return true
	})
	// With //lean:may_panic the contract permits the panic too.
	if has && !trusted && !docHas(fd.Doc, "//lean:may_panic") {
		t.checkBlockOrder(fd)
	}
}

// blockingUse says what is wrong with the use of fn, a function with the
// directive, at the last node of stack, or "": a call of its name that runs
// where it is written is right.
func (t *translator) blockingUse(stack []ast.Node, fn *types.Func) string {
	id := stack[len(stack)-1]
	called := false
	for i := len(stack) - 2; i >= 0; i-- {
		switch n := stack[i].(type) {
		case *ast.CallExpr:
			if !called && n.Fun.Pos() <= id.Pos() && id.End() <= n.Fun.End() && t.callee(n) != nil && t.callee(n).Origin() == fn.Origin() {
				called = true
				if i > 0 {
					switch stack[i-1].(type) {
					case *ast.DeferStmt:
						return "a defer of"
					case *ast.GoStmt:
						return "a go statement with"
					}
				}
			}
		case *ast.FuncLit:
			return "a function literal that uses"
		}
	}
	if !called {
		return "a function value of"
	}
	return ""
}

// checkBlocks rejects a //lean:may_block that nothing in the function needs:
// it would only make the contract weaker.
func (f *funcCtx) checkBlocks() {
	if f.mayBlock && !f.canBlock {
		f.t.errorf(f.fd.Pos(), "%s on %s, which has no loop of its own without a //lean:decreases, and calls no function with the directive. Remove it: it only makes the contract weaker", mayBlockDirective, f.fd.Name.Name)
	}
}
