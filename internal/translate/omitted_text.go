package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// Strings that code left out of the model makes of memory that can change (issue #1535).
//
// A string of the model has no memory. But unsafe.String(&b[0], len(b)) gives one that
// changes with b, and the code can put it in a package-level variable, also through a
// function that is translated (put(s)) or a helper that gives it back (b2s(b)). A
// function with no body, as one in assembly, can make one too (issue #1790). A
// //lean:trusted body has its own check (trustedtext.go).

// textMakers are the functions of the package that can give such a string back, and lost is a
// place that can put one where go2lean does not follow it, or nil.
type textMakers struct {
	gives map[*types.Func]bool
	lost  ast.Node
}

// sharedTexts follows each string that the package makes with unsafe.
func (t *translator) sharedTexts() *textMakers {
	if t.texts != nil {
		return t.texts
	}
	m := &textMakers{gives: map[*types.Func]bool{}}
	t.texts = m
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		if fd.Body == nil && !docHas(fd.Doc, "//lean:trusted") && holdsText(fn.Type().(*types.Signature).Results()) {
			m.gives[fn] = true
		}
	})
	bodies := map[*ast.FuncDecl]*bodyFlow{}
	look := func(fd *ast.FuncDecl, fn *types.Func) (changed bool) {
		if fd == nil || fd.Body == nil || docHas(fd.Doc, "//lean:trusted") {
			return false
		}
		b := bodies[fd]
		if b == nil {
			if !t.mayShareText(m, fd.Body) {
				return false
			}
			b = t.newBodyFlow(fd)
			b.followText = true
			bodies[fd] = b
		}
		b.eachSharedText(m, func(e ast.Expr) {
			use := b.text(e)
			if use&usedTextKeep != 0 || use != 0 && fn == nil {
				if m.lost == nil {
					m.lost = e
				}
			} else if use != 0 && !m.gives[fn] {
				m.gives[fn], changed = true, true
			}
		})
		return changed
	}
	look(t.initCode(), nil)
	for changed := true; changed; {
		changed = false
		t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) { changed = look(fd, fn) || changed })
	}
	look(t.initCode(), nil) // it can call a function that gives one
	if m.lost == nil {
		m.lost = t.namesLost()
	}
	return m
}

// namesLost gives a place in the code of the package, other than in what is translated, that can
// get a string from another package of the program that lost one: x.Get() after x.Set(b), or
// dep.Cur. It is nil if there is none. A recover can get one from each package below this one, as
// a panic goes through the functions of the packages between.
func (t *translator) namesLost() (at ast.Node) {
	loses := map[*types.Package]bool{}
	from := func(p *types.Package) bool {
		if p == nil || p == t.pkg || !t.isDep(p) && !t.otherModule(p) {
			return false
		}
		if _, ok := loses[p]; !ok {
			d := t.depFactsOf(p)
			loses[p] = d.givesText == nil || d.losesText
		}
		return loses[p]
	}
	look := func(fd *ast.FuncDecl, fn *types.Func) {
		if at != nil || fd == nil || fd.Body == nil || docHas(fd.Doc, "//lean:trusted") || fn != nil && t.scope != nil && t.scope.reach[fn] {
			return
		}
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			id, ok := n.(*ast.Ident)
			if !ok || at != nil {
				return at == nil
			}
			switch o := t.info.Uses[id].(type) {
			case *types.Builtin:
				if o.Name() == "recover" && slices.ContainsFunc(t.codeImports(), from) {
					at = id
				}
			case *types.Var, *types.TypeName: // an interface of this package can hide a value of the type
				if holdsText(o.Type()) && from(o.Pkg()) {
					at = id
				}
			case *types.Func:
				name := o.Name()
				if methodByName(o) {
					name = ""
				} else if !passesText(o) {
					break
				}
				if from(o.Pkg()) {
					at = id
				} else if recv := o.Signature().Recv(); name == "" || recv != nil && types.IsInterface(recv.Type()) {
					// It can be a method of a type that only an interface names here.
					if t.hiddenTexts(func(d *depFacts) bool { return d.losesText && d.textMethods[name]&passesIt != 0 }) {
						at = id
					}
				}
			}
			return at == nil
		})
	}
	t.eachFunc(look)
	look(t.initCode(), nil)
	return at
}

// The flags of depFacts.textMethods.
const (
	givesIt  = 1 << iota // the result can share memory with a slice (textMakers.gives)
	passesIt             // passesText
)

// findTextMethods gives the flags of the methods of the package by the name of the method, and
// those of all of them for "". An interface can hide the type of its value, so a call through one
// can run each method with its name, also of a type that is not exported (issue #1794).
func (t *translator) findTextMethods() map[string]int {
	out := map[string]int{}
	for _, m := range t.allMethods() {
		use := 0
		if t.sharedTexts().gives[m] {
			use |= givesIt
		}
		if passesText(m) {
			use |= passesIt
		}
		out[m.Name()] |= use
		out[""] |= use
	}
	return out
}

// hiddenTexts tells if is holds for the facts of a package below this one, or if go2lean cannot
// read one.
func (t *translator) hiddenTexts(is func(*depFacts) bool) bool {
	return slices.ContainsFunc(t.codeImports(), func(p *types.Package) bool {
		d := t.depFactsOf(p)
		return d.givesText == nil || is(d)
	})
}

// codeImports is programImports with the packages of other modules.
func (t *translator) codeImports() []*types.Package {
	return slices.DeleteFunc(slices.Clone(t.importsOf(t.pkg)), func(p *types.Package) bool { return !t.isDep(p) && !t.otherModule(p) })
}

// passesText tells if a call of the function can give a string back, in a result or in a place
// behind a parameter.
func passesText(fn *types.Func) bool {
	sig := fn.Signature()
	return holdsText(sig.Results()) || slices.ContainsFunc(slices.Collect(sig.Params().Variables()), func(p *types.Var) bool { return textPlace(p.Type(), false) })
}

// methodByName tells if fn is a function of package reflect that gives a method of a value or a type.
func methodByName(fn *types.Func) bool {
	return fn.Pkg() != nil && fn.Pkg().Path() == "reflect" && slices.Contains([]string{"Method", "MethodByName", "Methods"}, fn.Name())
}

// checkOmittedText rejects each package-level variable that changes and that can get a string
// with memory that other code writes.
func (t *translator) checkOmittedText(decls []*ast.GenDecl) {
	for _, d := range decls {
		for _, s := range d.Specs {
			vs := s.(*ast.ValueSpec)
			for _, id := range vs.Names {
				o := t.info.Defs[id]
				if o == nil || t.stateRejected[vs] || !t.isStateObj(o) || !holdsText(o.Type()) {
					continue
				}
				where := ""
				if at := t.sharedTexts().lost; at != nil {
					where = "the code at " + t.filePos(at.Pos()) + " makes such a string with unsafe or in assembly, and go2lean does not see that it stays out of the variable"
				} else if at := t.importerTexts(); at != "" {
					where = at + " (issue #1532)"
				} else {
					return
				}
				what := "the package-level variable " + id.Name + ", which can have a string that shares memory with a slice"
				t.unsupportedFix(vs, what, what+": "+where+". The model, which leaves that code out, would not see a write to the slice (issue #1535)",
					"Make a new string: string(b) or strings.Clone(s).")
				t.stateRejected[vs] = true
			}
		}
	}
}

// givesShared tells if the function can give a string back that shares memory.
func (t *translator) givesShared(m *textMakers, fn *types.Func) bool {
	fn = fn.Origin()
	if methodByName(fn) {
		return t.hiddenTexts(func(d *depFacts) bool { return d.textMethods[""]&givesIt != 0 }) || slices.ContainsFunc(t.allMethods(), func(m2 *types.Func) bool { return m.gives[m2] })
	}
	if recv := fn.Type().(*types.Signature).Recv(); recv != nil && types.IsInterface(recv.Type()) {
		return slices.ContainsFunc(t.namedMethods(fn.Name()), func(m2 *types.Func) bool {
			return !types.IsInterface(m2.Type().(*types.Signature).Recv().Type()) && t.givesShared(m, m2)
		}) || holdsText(fn.Type().(*types.Signature).Results()) && t.hiddenTexts(func(d *depFacts) bool { return d.textMethods[fn.Name()]&givesIt != 0 })
	}
	if fn.Pkg() == nil || t.isStd(fn) {
		return fn.FullName() == "reflect.NewAt"
	}
	if fn.Pkg() == t.pkg {
		return m.gives[fn]
	}
	d := t.depFactsOf(fn.Pkg())
	return d.givesText == nil && holdsText(fn.Type().(*types.Signature).Results()) || d.givesText[funcKey(fn)]
}

// mayShareText tells if the body has an unsafe.Pointer, unsafe.String or a function that gives
// a string that shares memory.
func (t *translator) mayShareText(m *textMakers, body *ast.BlockStmt) (found bool) {
	ast.Inspect(body, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			switch o := t.info.Uses[id].(type) {
			case *types.Builtin:
				found = found || o.Name() == "String"
			case *types.Func:
				found = found || t.givesShared(m, o) || t.asmWritesText(o)
			}
		}
		if e, ok := n.(ast.Expr); ok && !found {
			ty := t.typeOf(e)
			found = ty != nil && isUnsafePointer(ty)
		}
		return !found
	})
	return found
}

// asmWritesText tells if fn is a function of the package with no body that can write a string
// through a parameter, or a method of an interface that can be one. A //lean:trusted function
// with no body has one that calls the assembly (lowerAsm), and its contract does not say whose
// memory the string has.
func (t *translator) asmWritesText(fn *types.Func) bool {
	fn = fn.Origin()
	sig := fn.Type().(*types.Signature)
	if sig.Recv() != nil && types.IsInterface(sig.Recv().Type()) {
		return slices.ContainsFunc(t.namedMethods(fn.Name()), func(m *types.Func) bool {
			return !types.IsInterface(m.Type().(*types.Signature).Recv().Type()) && t.asmWritesText(m)
		})
	}
	if fn.Pkg() != t.pkg {
		return false
	}
	fd := t.declOf(fn)
	return fd != nil && (fd.Body == nil || t.runsAsm(fn)) && slices.ContainsFunc(allParams(sig), func(p *types.Var) bool {
		// The conversion to an unsafe.Pointer counts itself (textHeader).
		return textPlace(p.Type(), false) && !isUnsafePointer(p.Type())
	})
}

// eachSharedText calls visit for each expression of the body that gives a string, or a value
// with a string in it, that can have memory that other code writes.
func (b *bodyFlow) eachSharedText(m *textMakers, visit func(ast.Expr)) {
	t := b.t
	calls := map[*ast.Ident]bool{}
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.CallExpr:
			if id := identOf(n.Fun); id != nil {
				if fn, ok := t.info.Uses[id].(*types.Func); ok {
					if calls[id] = true; t.givesShared(m, fn) {
						visit(n)
					}
					return true
				}
			}
			switch {
			case t.isUnsafeCall(n, "String"):
				if !b.ownBytes(n.Args[0]) {
					visit(n)
				}
			case !t.info.Types[n.Fun].IsType() || len(n.Args) != 1:
			case isUnsafePointer(t.typeOf(n)):
				if x := b.textHeader(n); x != nil {
					visit(x)
				}
			case isUnsafePointer(t.typeOf(n.Args[0])) && holdsText(t.typeOf(n)) && !b.textBefore(n):
				visit(n)
			}
		case *ast.Ident:
			fn, ok := t.info.Uses[n].(*types.Func)
			if ok && (!calls[n] && t.givesShared(m, fn) || t.asmWritesText(fn)) && m.lost == nil {
				m.lost = n // a function value, or a place for a string
			}
		}
		return true
	})
}

// ownBytes tells if p points to memory that the body made and that no other code can write
// after the string has it: &x[0] or unsafe.SliceData(x). The bytes of a string count too.
func (b *bodyFlow) ownBytes(p ast.Expr) bool {
	var x ast.Expr
	switch p := ast.Unparen(p).(type) {
	case *ast.UnaryExpr:
		if ix, ok := ast.Unparen(p.X).(*ast.IndexExpr); ok && p.Op == token.AND {
			x = ix.X
		}
	case *ast.CallExpr:
		if b.t.isUnsafeCall(p, "StringData") {
			return true
		}
		if b.t.isUnsafeCall(p, "SliceData") {
			x = p.Args[0]
		}
	}
	return x != nil && b.ownSlice(x)
}

// ownSlice tells if x is a local slice with new memory that no other code can write later.
func (b *bodyFlow) ownSlice(x ast.Expr) bool {
	id, ok := ast.Unparen(x).(*ast.Ident)
	return ok && isSliceType(b.t.typeOf(id)) && b.detached(id)
}

// textBefore tells if the conversion c of an unsafe.Pointer gives no string that was not one
// before, as (*T)(unsafe.Pointer(p)) for a p with no memory but strings, or if the bytes are
// new: (*string)(unsafe.Pointer(&x)).
func (b *bodyFlow) textBefore(c *ast.CallExpr) bool {
	t := b.t
	from, ok := ast.Unparen(c.Args[0]).(*ast.CallExpr)
	if !ok || !t.info.Types[from.Fun].IsType() || len(from.Args) != 1 {
		return false
	}
	p := ast.Unparen(from.Args[0])
	ptr, ok := t.typeOf(p).Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	if types.Identical(t.typeOf(p), t.typeOf(c)) || holdsText(ptr.Elem()) && !holdsVisible(ptr.Elem()) {
		return true
	}
	at, ok := p.(*ast.UnaryExpr)
	return ok && at.Op == token.AND && b.ownSlice(at.X)
}

// textHeader gives the string x if c is unsafe.Pointer(&x) and the code can write the string
// through it, as a reflect.StringHeader. A read, as in *(*[]byte)(unsafe.Pointer(&x)), does not.
func (b *bodyFlow) textHeader(c *ast.CallExpr) ast.Expr {
	t := b.t
	if _, ok := b.textAddress(c); !ok {
		return nil
	}
	if conv, ok := b.outer(c).(*ast.CallExpr); ok && t.info.Types[conv.Fun].IsType() {
		if types.Identical(t.typeOf(conv), t.typeOf(c.Args[0])) {
			return nil // the same type again
		}
		if star, ok := b.outer(conv).(*ast.StarExpr); ok {
			switch p := b.outer(star).(type) {
			case *ast.UnaryExpr:
				if p.Op != token.AND {
					return nil
				}
			case *ast.AssignStmt:
				if !slices.ContainsFunc(p.Lhs, func(l ast.Expr) bool { return ast.Unparen(l) == star }) {
					return nil
				}
			case *ast.ReturnStmt, *ast.CallExpr, *ast.ValueSpec, *ast.BinaryExpr:
				return nil
			}
		}
	}
	at, ok := ast.Unparen(c.Args[0]).(*ast.UnaryExpr)
	if !ok || at.Op != token.AND {
		return c.Args[0]
	}
	return at.X
}

// textParam is what text gives for the argument e of the call c of a function of the package:
// what the function does with its parameter. ok is false if go2lean does not look at it.
func (b *bodyFlow) textParam(c *ast.CallExpr, e ast.Expr) (use memUse, ok bool) {
	t := b.t
	fn := t.callee(c)
	if fn == nil || fn.Origin().Pkg() != t.pkg {
		return 0, false
	}
	fn = fn.Origin()
	sig := fn.Type().(*types.Signature)
	fd := t.declOf(fn)
	i := slices.Index(recvArgs(t, c), e)
	ps := allParams(sig)
	if fd == nil || fd.Body == nil || sig.Variadic() || i < 0 || i >= len(ps) {
		return 0, false
	}
	p := ps[i]
	if t.textParams == nil {
		t.textParams = map[*types.Var]memUse{}
	}
	if use, ok := t.textParams[p]; ok {
		return use, true
	}
	t.textParams[p] = textLost // for a function that calls itself
	to := t.newBodyFlow(fd)
	to.followText = true
	for _, id := range to.uses[p] {
		use |= to.text(id)
	}
	t.textParams[p] = use
	return use, true
}
