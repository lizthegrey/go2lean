package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// Strings that unsafe makes in a //lean:trusted body (issue #1205).
//
// A string of the model has no memory. But unsafe.String(&b[0], len(b)) and
// *(*string)(unsafe.Pointer(&b)) give a string with the memory of b, which changes
// with b. text follows such a string from the place where unsafe makes it. The other
// way around, unsafe.StringData gives the bytes of a string, which a slice can have:
// see dataUse.

// textLost is the use of a string that go2lean does not follow.
const textLost = usedText | usedTextKeep

// text tells where a string, or a value with strings in it, goes that has memory of a
// parameter: e. It gives usedText if a result can have it, and usedTextKeep too if
// another place can.
func (b *bodyFlow) text(e ast.Expr) (use memUse) {
	seen := map[*types.Var]bool{}
	todo := []ast.Expr{e}
	flow := func(v *types.Var) {
		if seen[v] {
			return
		}
		seen[v] = true
		if b.results[v] {
			use |= usedText
		}
		if b.litResults[v] {
			use |= textLost
		}
		for _, id := range b.uses[v] {
			todo = append(todo, id)
		}
	}
	for len(todo) > 0 {
		e, todo = todo[0], todo[1:]
		use |= b.textUse(e, flow)
	}
	return use
}

// textUse is text for one use of a value. It calls flow for each local variable that
// takes the value.
func (b *bodyFlow) textUse(e ast.Expr, flow func(*types.Var)) memUse {
	t := b.t
	for holdsText(t.typeOf(e)) {
		switch p := b.parent[e].(type) {
		case *ast.ParenExpr, *ast.StarExpr, *ast.BinaryExpr, *ast.UnaryExpr, *ast.CompositeLit:
			e = p.(ast.Expr) // s + "" can be s
		case *ast.SelectorExpr:
			if s := t.info.Selections[p]; s == nil || s.Kind() != types.FieldVal {
				return textLost
			}
			e = p
		case *ast.SliceExpr:
			if p.X != e {
				return 0
			}
			e = p
		case *ast.IndexExpr:
			if p.X != e {
				if b.written(p) {
					return textLost // m[s] = v keeps the key
				}
				return 0
			}
			e = p
		case *ast.KeyValueExpr:
			lit, ok := b.parent[p].(*ast.CompositeLit)
			if !ok {
				return textLost
			}
			e = lit
		case *ast.TypeAssertExpr:
			if p.Type != nil {
				e = p
				continue
			}
			as, ok := b.parent[p].(*ast.AssignStmt)
			if !ok {
				return 0
			}
			sw, ok := b.parent[as].(*ast.TypeSwitchStmt)
			if !ok {
				return textLost
			}
			for _, cc := range sw.Body.List {
				if v, ok := t.info.Implicits[cc].(*types.Var); ok {
					flow(v)
				}
			}
			return 0
		case *ast.CallExpr:
			if !b.textArg(p, e) {
				return 0
			}
			if b.followText {
				if use, ok := b.textParam(p, e); ok {
					if use == usedText {
						e = p
						continue
					}
					return use
				}
			}
			if t.info.Types[p.Fun].IsType() && !isUnsafePointer(t.typeOf(p)) || b.givesText(p, e) {
				e = p
				continue
			}
			return textLost
		case *ast.AssignStmt:
			if slices.Contains(p.Lhs, e) {
				return 0
			}
			return b.textInto(p.Lhs, slices.Index(p.Rhs, e), len(p.Rhs), flow)
		case *ast.ValueSpec:
			var lhs []ast.Expr
			for _, id := range p.Names {
				lhs = append(lhs, id)
			}
			return b.textInto(lhs, slices.Index(p.Values, e), len(p.Values), flow)
		case *ast.RangeStmt:
			if p.X != e {
				return 0
			}
			var lhs []ast.Expr
			for _, x := range []ast.Expr{p.Key, p.Value} {
				if x != nil {
					lhs = append(lhs, x)
				}
			}
			return b.textInto(lhs, 0, -1, flow)
		case *ast.ReturnStmt:
			if b.inLit(p) {
				return textLost
			}
			res := t.funcObj(b.fd).Type().(*types.Signature).Results()
			for i := 0; i < res.Len(); i++ {
				// A deferred function literal can use a named result after this.
				if (len(p.Results) != res.Len() || p.Results[i] == e) && holdsText(res.At(i).Type()) {
					flow(res.At(i))
				}
			}
			return usedText
		case *ast.ExprStmt, *ast.CaseClause, *ast.SwitchStmt:
			return 0
		default:
			return textLost
		}
	}
	return 0
}

// written tells if the place e is a target of an assignment.
func (b *bodyFlow) written(e ast.Expr) bool {
	switch p := b.parent[e].(type) {
	case *ast.ParenExpr:
		return b.written(p)
	case *ast.AssignStmt:
		return slices.Contains(p.Lhs, e)
	case *ast.RangeStmt:
		return p.X != e
	case *ast.IncDecStmt:
		return true
	}
	return false
}

// textInto is textUse for an assignment of the value i of n values to lhs. A field or
// an element of an array of a local variable goes to the variable.
func (b *bodyFlow) textInto(lhs []ast.Expr, i, n int, flow func(*types.Var)) (use memUse) {
	t := b.t
	if len(lhs) == n {
		lhs = lhs[i : i+1]
	}
	for _, l := range lhs {
		if id, ok := l.(*ast.Ident); ok && id.Name == "_" || !holdsText(t.typeOf(l)) {
			continue
		}
		if v := b.rootVar(l); v != nil {
			flow(v)
		} else {
			use |= textLost
		}
	}
	return use
}

// rootVar gives the local variable that holds the place e in itself, with no pointer
// between them, or nil.
func (b *bodyFlow) rootVar(e ast.Expr) *types.Var {
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.SelectorExpr:
			if s := b.t.info.Selections[x]; s == nil || s.Indirect() {
				return nil
			}
			e = x.X
		case *ast.IndexExpr:
			if _, ok := b.t.typeOf(x.X).Underlying().(*types.Array); !ok {
				return nil
			}
			e = x.X
		case *ast.Ident:
			if v, ok := b.t.info.ObjectOf(x).(*types.Var); ok && !isGlobalVar(v) {
				return v
			}
			return nil
		default:
			return nil
		}
	}
}

// textArg tells if the call c can keep the string in its argument e or give it back:
// not if it only reads or copies the bytes.
func (b *bodyFlow) textArg(c *ast.CallExpr, e ast.Expr) bool {
	t := b.t
	if t.info.Types[c.Fun].IsType() || !slices.Contains(c.Args, e) {
		return true // a conversion to []byte copies: its type holds no text
	}
	if id := identOf(c.Fun); id != nil {
		if bi, ok := t.info.Uses[id].(*types.Builtin); ok {
			switch bi.Name() {
			case "len", "cap", "print", "println", "delete", "clear", "close":
				return false
			case "copy", "append":
				return !isString(t.typeOf(e)) || c.Args[0] == e || holdsText(t.typeOf(c.Args[0]))
			}
			return true
		}
	}
	fn := t.callee(c)
	return fn == nil || fn.Pkg() == nil || !copiesText(fn) || keepsText(c, fn, e) || !isString(t.typeOf(e))
}

// keepsText tells if the call c of a function fn of strconv or fmt can give back a part
// of its argument e, and not a copy: Errorf gives a format with no verb to errors.New.
func keepsText(c *ast.CallExpr, fn *types.Func, e ast.Expr) bool {
	switch fn.FullName() {
	case "strconv.Unquote", "strconv.UnquoteChar", "strconv.QuotedPrefix":
		return true
	case "fmt.Errorf":
		return c.Args[0] == e
	}
	return false
}

// copiesText tells if the function fn of the standard library copies the bytes of
// each string that it gets, except where keepsText says that it does not.
func copiesText(fn *types.Func) bool {
	switch path := fn.Pkg().Path(); path {
	case "strconv", "fmt":
		return true
	case "strings", "bytes":
		key := funcKey(fn)
		return key == "Clone" || strings.HasPrefix(key, "Builder.Write") || strings.HasPrefix(key, "Buffer.Write")
	}
	return false
}

// givesText tells if the call c, which gets a string in e, can put it only in its result.
func (b *bodyFlow) givesText(c *ast.CallExpr, e ast.Expr) bool {
	t := b.t
	if id := identOf(c.Fun); id != nil {
		if bi, ok := t.info.Uses[id].(*types.Builtin); ok {
			// The memory after the end of the first argument takes the string too.
			return bi.Name() == "min" || bi.Name() == "max" || bi.Name() == "append" && b.rootVar(c.Args[0]) != nil && !b.isParam(c.Args[0]) || bi.Name() == "append" && b.newValue(c.Args[0], nil)
		}
	}
	fn := t.callee(c)
	if fn == nil || fn.Pkg() == nil || fn.Type().(*types.Signature).Recv() != nil || t.otherModule(fn.Pkg()) {
		return false
	}
	return keepsText(c, fn, e) || slices.Contains([]string{"strings", "bytes", "unicode/utf8", "path", "path/filepath", "errors"}, fn.Pkg().Path()) && fn.Name() != "As"
}

func (b *bodyFlow) isParam(e ast.Expr) bool {
	_, ok := b.paramIndex(e)
	return ok
}

// holdsText tells if a value of type ty can have a string in it, or in memory that it
// reaches. An error can: Error gives it. So can a type of the standard library that
// is never written, such as a *regexp.Regexp, which keeps its pattern.
func holdsText(ty types.Type) (holds bool) {
	if tup, ok := ty.(*types.Tuple); ok {
		for i := 0; i < tup.Len(); i++ {
			holds = holds || holdsText(tup.At(i).Type())
		}
		return holds
	}
	if ty == nil {
		return true
	}
	typesIn(ty, func(ty types.Type) {
		switch u := ty.Underlying().(type) {
		case *types.Basic:
			holds = holds || u.Info()&types.IsString != 0 || u.Kind() == types.UnsafePointer
		case *types.Interface, *types.Signature:
			holds = true
		}
		holds = holds || isTypeParam(ty)
	})
	return holds
}

// mostlyAsked: a type of the standard library whose methods, but for a few
// (asksIn), write nothing.
func mostlyAsked(ty types.Type) bool {
	path, name, isPtr := sysNamed(ty)
	return neverWritten(ty) || isPtr && slices.Contains([]string{"regexp.Regexp", "strings.Replacer", "time.Location"}, path+"."+name)
}

// textPlace tells if a parameter of type ty has a place for a string that lives after
// the call: one behind a pointer, a slice or a map. If asked is true, the body only asks
// the values of a type that is never written (onlyAsked), so they are no such place.
func textPlace(ty types.Type, asked bool) bool {
	if asked && mostlyAsked(ty) && ty.String() != "*log.Logger" { // SetPrefix keeps a string
		return false
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return u.Kind() == types.UnsafePointer
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if textPlace(u.Field(i).Type(), asked) {
				return true
			}
		}
		return false
	case *types.Array:
		return textPlace(u.Elem(), asked)
	}
	return holdsText(ty)
}

// onlyAsked tells if the function fn, and each function of the package that gets the
// value from it, uses its parameter p only to read it, to compare it and to give it to
// the standard library. So no code writes a *regexp.Regexp in p: *p = *q.
func (t *translator) onlyAsked(fn *types.Func, p *types.Var, seen map[*types.Var]bool) bool {
	if seen[p] {
		return true
	}
	fd := t.declOf(fn)
	if fd == nil || fd.Body == nil {
		return false
	}
	return t.newBodyFlow(fd).asksVar(p, seen)
}

// asksVar tells if each use of the variable v is one that onlyAsked permits.
func (b *bodyFlow) asksVar(v *types.Var, seen map[*types.Var]bool) bool {
	seen[v] = true
	return !slices.ContainsFunc(b.uses[v], func(id *ast.Ident) bool { return !b.asks(id, seen) })
}

// asks tells if the code around e, a part of a parameter, is a use that onlyAsked permits.
func (b *bodyFlow) asks(e ast.Expr, seen map[*types.Var]bool) bool {
	t := b.t
	c, _ := e.(*ast.CallExpr)
	std := c != nil && t.callee(c) != nil && t.callee(c).Pkg() != nil && isStdPath(t.callee(c).Pkg().Path())
	reaches := false
	typesIn(t.typeOf(e), func(ty types.Type) {
		switch u := ty.Underlying().(type) {
		case *types.Basic:
			reaches = reaches || u.Kind() == types.UnsafePointer || u.Kind() == types.Uintptr
		case *types.Interface, *types.Signature:
			reaches = reaches || !std || !isError(ty) // no error of the library has such a value
		}
		reaches = reaches || mostlyAsked(ty) || isTypeParam(ty)
	})
	if !reaches {
		return true
	}
	switch p := b.parent[e].(type) {
	case *ast.ParenExpr:
		return b.asks(p, seen)
	case *ast.ExprStmt:
		return true
	case *ast.BinaryExpr:
		return true // a comparison
	case *ast.AssignStmt:
		if p.Tok != token.DEFINE || !slices.Contains(p.Rhs, e) {
			return false
		}
		for _, x := range p.Lhs {
			if x.(*ast.Ident).Name == "_" {
				continue
			}
			v, ok := t.info.Defs[x.(*ast.Ident)].(*types.Var)
			if !ok || !seen[v] && !b.asksVar(v, seen) {
				return false
			}
		}
		return true
	case *ast.SelectorExpr:
		if s := t.info.Selections[p]; s == nil || s.Kind() == types.FieldVal {
			return s != nil && b.asks(p, seen)
		}
		c, ok := b.parent[p].(*ast.CallExpr)
		fn := t.info.Uses[p.Sel].(*types.Func).Origin()
		return ok && c.Fun == p && b.asksIn(c, fn, fn.Type().(*types.Signature).Recv(), seen)
	case *ast.CallExpr:
		fn := t.callee(p)
		i := slices.Index(p.Args, e)
		if fn == nil || i < 0 {
			return false
		}
		fn = fn.Origin()
		sig := fn.Type().(*types.Signature)
		return (!sig.Variadic() || i < sig.Params().Len()-1) && b.asksIn(p, fn, sig.Params().At(i), seen)
	}
	return false
}

// asksIn is asks for a value that the call c gives to the parameter p of fn.
func (b *bodyFlow) asksIn(c *ast.CallExpr, fn *types.Func, p *types.Var, seen map[*types.Var]bool) bool {
	switch {
	case fn.Pkg() == nil || isTypeParam(p.Type()) || fn.Name() == "UnmarshalText":
		return false
	case fn.Pkg() == b.t.pkg:
		if types.IsInterface(p.Type()) || !b.t.onlyAsked(fn, p, seen) {
			return false
		}
	case !isStdPath(fn.Pkg().Path()):
		return false
	case !mostlyAsked(p.Type()):
		// reflect and encoding/json can write a value that they get as an any.
		// flag.TextVar and others write one with UnmarshalText (issue #1297).
		it, ok := p.Type().Underlying().(*types.Interface)
		if !ok || it.NumMethods() == 0 {
			return false
		}
		if m, _, _ := types.LookupFieldOrMethod(it, false, nil, "UnmarshalText"); m != nil {
			return false
		}
	}
	return b.asks(c, seen)
}

// dataUse gives usedRetyped if the bytes of a string that the body reads through
// unsafe can live after the call in a slice or a pointer, with usedTextKeep if it is
// not only in a result. Memory that is a string for one place and bytes for the other
// has two types.
func (b *bodyFlow) dataUse() (use memUse) {
	t := b.t
	from := func(e ast.Expr, st flowState) {
		if u := b.memory(e, st); u&usedRetyped != 0 {
			if use |= usedRetyped; u&usedKeep != 0 {
				use |= usedTextKeep
			}
		}
	}
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		if t.isUnsafeCall(c, "StringData") {
			from(c, flowState{shared: true, other: true})
			return true
		}
		if ty, ok := b.textAddress(c); ok {
			if !holdsVisible(ty) {
				from(c, flowState{shared: true, from: ty})
			}
			return true
		}
		if fn := t.callee(c); fn != nil && fn.Pkg() != nil && (fn.Pkg() == t.pkg || t.isDep(fn.Pkg())) {
			for i, a := range recvArgs(t, c) {
				if holdsText(t.typeOf(a)) && !holdsVisible(t.typeOf(a)) && t.paramUse(fn, i)&usedRetyped != 0 {
					from(c, flowState{shared: true, other: true})
					use |= t.paramUse(fn, i) & usedTextKeep
				}
			}
		}
		return true
	})
	return use
}

// textAddress gives T if c is a conversion of a *T to unsafe.Pointer and T holds text.
func (b *bodyFlow) textAddress(c *ast.CallExpr) (types.Type, bool) {
	if tv := b.t.info.Types[c.Fun]; !tv.IsType() || !isUnsafePointer(tv.Type) || len(c.Args) != 1 {
		return nil, false
	}
	p, ok := b.t.typeOf(c.Args[0]).Underlying().(*types.Pointer)
	if !ok || !holdsText(p.Elem()) {
		return nil, false
	}
	return p.Elem(), true
}

// setsText tells if the body can write a string through unsafe: with its address, as a
// reflect.StringHeader.
func (b *bodyFlow) setsText() (sets bool) {
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		if c, ok := n.(*ast.CallExpr); ok {
			_, addr := b.textAddress(c)
			sets = sets || addr
		}
		return !sets
	})
	return sets
}

// givesAddress tells if a value of type ty, or one of the results in it, is an address
// that says nothing of the type of the memory.
func givesAddress(ty types.Type) bool {
	for i, n := 0, resultCount(ty); i < n; i++ {
		if r := resultType(ty, i); isUnsafePointer(r) || isUintptr(r) {
			return true
		}
	}
	return false
}

// textOf tells if the call c, which gets memory in e with another type or as an
// address, can give that memory back in a string. A function of the standard library
// makes a new string from bytes, except reflect.
func (b *bodyFlow) textOf(c *ast.CallExpr, e ast.Expr) bool {
	fn := b.t.callee(c)
	if fn != nil && fn.Pkg() != nil && isStdPath(fn.Pkg().Path()) && fn.Pkg().Path() != "reflect" && !holdsText(b.t.typeOf(e)) {
		return false
	}
	return holdsText(b.t.typeOf(c))
}

// retypes tells if the function fn of the package, or a function that its body names,
// directly or not, can give memory another type.
func (t *translator) retypes(fn *types.Func) bool {
	if t.retyping == nil {
		t.retyping = map[*types.Func]bool{}
		names := map[*types.Func][]*types.Func{}
		t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
			t.retyping[fn], names[fn] = t.retypesHere(fd)
		})
		for changed := true; changed; {
			changed = false
			for fn, gs := range names {
				if !t.retyping[fn] && slices.ContainsFunc(gs, func(g *types.Func) bool { return t.retyping[g] }) {
					t.retyping[fn], changed = true, true
				}
			}
		}
	}
	return t.retyping[fn.Origin()]
}

// retypesHere tells if the function fd can give memory another type itself: with unsafe
// or reflect, a conversion of a pointer to a struct to one of another type, or a
// function of another package that can, or as it has no body. It also gives the functions of
// the package that fd names. A call of a method of an interface names each method with
// that name.
func (t *translator) retypesHere(fd *ast.FuncDecl) (can bool, names []*types.Func) {
	if fd.Body == nil {
		return true, nil
	}
	name := func(fn *types.Func) {
		if fn = fn.Origin(); fn.Pkg() == t.pkg {
			names = append(names, fn)
		} else if fn.Pkg() != nil && t.isDep(fn.Pkg()) {
			can = can || !t.depFactsOf(fn.Pkg()).noRetypes[funcKey(fn)]
		}
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.CallExpr:
			if t.info.Types[n.Fun].IsType() && len(n.Args) == 1 {
				p, ok := t.typeOf(n.Args[0]).Underlying().(*types.Pointer)
				q, ok2 := t.typeOf(n.Fun).Underlying().(*types.Pointer)
				can = can || ok && ok2 && !types.Identical(p.Elem(), q.Elem())
			}
		case *ast.Ident:
			obj := t.info.Uses[n]
			if obj == nil {
				break
			}
			if p, ok := obj.(*types.PkgName); ok {
				can = can || p.Imported() == types.Unsafe || p.Imported().Path() == "reflect"
			}
			can = can || obj.Pkg() == types.Unsafe || obj.Pkg() != nil && obj.Pkg().Path() == "reflect"
			switch obj := obj.(type) {
			case *types.Func:
				name(obj)
				if recv := obj.Type().(*types.Signature).Recv(); recv != nil && types.IsInterface(recv.Type()) {
					for _, m := range t.namedMethods(obj.Name()) {
						name(m)
					}
				}
			case *types.Var:
				if isGlobalVar(obj) && (obj.Pkg() == t.pkg || t.isDep(obj.Pkg())) && (holdsCode(obj.Type()) || t.holdsInterface(obj.Type())) {
					// Any function can be in the variable.
					for _, p := range append(t.programImports(), t.pkg) {
						can = can || slices.ContainsFunc(t.directImports(p), func(q *types.Package) bool { return q == types.Unsafe || q.Path() == "reflect" })
					}
				}
			}
		}
		return !can
	})
	return can, names
}
