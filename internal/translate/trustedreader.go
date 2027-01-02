package translate

import (
	"go/ast"
	"go/types"
)

// A bytes.Reader has the slice that bytes.NewReader got (issue #1534). Nothing writes the slice
// through it, and no error has it, so most uses of a new reader are no problem for the slice:
// http.Post(url, "", bytes.NewReader(b)). But where the caller gets the reader, a later write of
// the slice changes what it reads.

// readerUse gives what param leaves out for the slice p that a bytes.Reader has: the caller can get
// the reader in a result, or in a place that lives after the call.
func (b *bodyFlow) readerUse(p *types.Var) (use memUse) {
	if b.fd.Body == nil || !b.makesReader() {
		return 0
	}
	b.asReader = true
	with := b.param(p)
	b.asReader = false
	sig := b.t.funcObj(b.fd).Type().(*types.Signature)
	for v := range sig.Results().Variables() {
		if b.t.holdsBytesReader(v.Type()) {
			use |= with & (usedResult | usedHidden | opaqueResult)
			if with&usedKeep != 0 {
				use |= with & usedLost // in a result that a defer sets
			}
		}
	}
	if with&usedKeep == 0 {
		return use
	}
	for _, q := range allParams(sig) {
		if q != p && b.t.holdsBytesReader(q.Type()) {
			use |= with & usedLost
		}
	}
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			if v, ok := b.t.info.Uses[id].(*types.Var); ok && !v.IsField() && isGlobalVar(v) && b.t.ofProgram(v.Pkg()) && b.t.holdsBytesReader(v.Type()) {
				use |= with & usedLost
			}
		}
		return true
	})
	return use
}

// makesReader tells if the body uses bytes.NewReader.
func (b *bodyFlow) makesReader() (found bool) {
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			fn, ok := b.t.info.Uses[id].(*types.Func)
			found = found || ok && fn.FullName() == "bytes.NewReader"
		}
		return !found
	})
	return found
}

// holdsBytesReader tells if a value of the type can have a *bytes.Reader in it: an error can if an error
// type of the program can.
func (t *translator) holdsBytesReader(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) {
		found = found || isError(ty) && t.errorHasReader()
		path, name, _ := sysNamed(ty)
		_, isFunc := ty.Underlying().(*types.Signature)
		found = found || path == "bytes" && name == "Reader" || isFunc || isTypeParam(ty) || types.IsInterface(ty) && !isError(ty)
	})
	return found
}

// errorHasReader tells if a type of the program with an Error method can have a *bytes.Reader in it.
func (t *translator) errorHasReader() bool {
	const yes, no = 1, 2
	if t.readerErrors == 0 {
		t.readerErrors = no // an error in an error counts by its own type
		for _, m := range t.namedMethods("Error") {
			if t.holdsBytesReader(typeOfRecv(m)) {
				t.readerErrors = yes
			}
		}
	}
	return t.readerErrors == yes
}

// usesReader tells if the body has an expression with the type *bytes.Reader.
func (t *translator) usesReader(body *ast.BlockStmt) (found bool) {
	ast.Inspect(body, func(n ast.Node) bool {
		if e, ok := n.(ast.Expr); ok && !found && t.typeOf(e) != nil {
			path, name, _ := sysNamed(t.typeOf(e))
			found = path == "bytes" && name == "Reader"
		}
		return !found
	})
	return found
}
