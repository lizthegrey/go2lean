package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"strings"
)

// A MarshalJSON of the type of a field (#928), as this one of Kit:
//
//	func (p Ports) MarshalJSON() ([]byte, error) {
//		var x Strings
//		for _, port := range p {
//			x = append(x, port.String())
//		}
//		return json.Marshal(x)
//	}
//
// json.Marshal gives it a copy of the field, and the model reads the whole field.
// So the method can do what it wants with this copy, if it always ends, and if it
// uses no other memory: no variable of a package, no pointer, no channel, no
// function value, and no write to an element, since a slice shares its elements
// with the field. jsonPure is a list of what it can have. A panic is no problem:
// net/http recovers it, and the unlock of the node is deferred.
//
// The handler can call the Error of the error that the method gives, with no lock.
// So this error is one of the library: the method has no value of a type with a
// method Error, and no interface but an error that a function gives it.

// jsonPure says why a method that json.Marshal calls can do more than that, or
// "". The method can be in another package of the program.
func (t *translator) jsonPure(fn *types.Func) string {
	if fn.Pkg() != t.pkg {
		if fn.Pkg() == nil || !t.isDep(fn.Pkg()) {
			return "a method of a package that go2lean does not read"
		}
		why, known := t.depFactsOf(fn.Pkg()).jsonPure[funcKey(fn)]
		if !known {
			return "a method that go2lean cannot read"
		}
		return why
	}
	p := &jsonPurity{t: t, busy: map[*types.Func]bool{}}
	return p.fn(fn)
}

// jsonPurities gives jsonPure for the methods of the package that json.Marshal
// can call.
func (t *translator) jsonPurities() map[string]string {
	out := map[string]string{}
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		if fd.Recv != nil && fd.Name.Name == "MarshalJSON" {
			out[funcKey(fn)] = t.jsonPure(fn)
		}
	})
	return out
}

type jsonPurity struct {
	t    *translator
	busy map[*types.Func]bool
	grow map[types.Object]bool // the variables that only append changes
}

func (p *jsonPurity) fn(fn *types.Func) string {
	var fd *ast.FuncDecl
	p.t.eachFunc(func(d *ast.FuncDecl, f *types.Func) {
		if f == fn {
			fd = d
		}
	})
	sig := fn.Type().(*types.Signature)
	switch {
	case fd == nil || fd.Body == nil:
		return "a function with no body"
	case p.busy[fn]:
		return "a function that calls itself"
	case sig.TypeParams() != nil || sig.RecvTypeParams() != nil:
		return "a function with type parameters"
	}
	if sig.Recv() != nil {
		if _, ptr := types.Unalias(sig.Recv().Type()).(*types.Pointer); ptr {
			return "a method of a pointer"
		}
	}
	p.busy[fn] = true
	defer delete(p.busy, fn)
	old := p.grow
	p.grow = p.growing(fd.Body)
	defer func() { p.grow = old }()
	return p.stmts(fd.Body.List)
}

// growing gives the local variables that start with var x T and that the body
// only assigns with x = append(x, …). No other code has their elements.
func (p *jsonPurity) growing(body *ast.BlockStmt) map[types.Object]bool {
	out := map[types.Object]bool{}
	ast.Inspect(body, func(n ast.Node) bool {
		if s, ok := n.(*ast.ValueSpec); ok && len(s.Values) == 0 {
			for _, id := range s.Names {
				out[p.t.info.Defs[id]] = true
			}
		}
		return true
	})
	ast.Inspect(body, func(n ast.Node) bool {
		a, ok := n.(*ast.AssignStmt)
		if !ok {
			return true
		}
		for _, l := range a.Lhs {
			id, ok := ast.Unparen(l).(*ast.Ident)
			if !ok {
				continue
			}
			obj := p.t.info.Uses[id]
			if obj == nil || !out[obj] {
				continue
			}
			c, ok := ast.Unparen(a.Rhs[0]).(*ast.CallExpr)
			if len(a.Rhs) != 1 || !ok || p.builtin(c) != "append" || p.t.info.Uses[identOf(c.Args[0])] != obj {
				delete(out, obj)
			}
		}
		return true
	})
	return out
}

func (p *jsonPurity) builtin(c *ast.CallExpr) string {
	if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok {
		if b, ok := p.t.info.Uses[id].(*types.Builtin); ok {
			return b.Name()
		}
	}
	return ""
}

func (p *jsonPurity) stmts(list []ast.Stmt) string {
	for _, s := range list {
		if why := p.stmt(s); why != "" {
			return why
		}
	}
	return ""
}

func (p *jsonPurity) stmt(s ast.Stmt) string {
	switch s := s.(type) {
	case nil, *ast.EmptyStmt:
		return ""
	case *ast.BlockStmt:
		return p.stmts(s.List)
	case *ast.BranchStmt:
		if s.Label == nil && s.Tok != token.GOTO {
			return ""
		}
	case *ast.DeclStmt:
		gd := s.Decl.(*ast.GenDecl)
		if gd.Tok != token.VAR && gd.Tok != token.CONST {
			break
		}
		for _, sp := range gd.Specs {
			if why := p.exprs(sp.(*ast.ValueSpec).Values); why != "" {
				return why
			}
		}
		return ""
	case *ast.AssignStmt:
		for _, l := range s.Lhs {
			if why := p.local(l); why != "" {
				return why
			}
		}
		return p.exprs(s.Rhs)
	case *ast.IncDecStmt:
		return p.local(s.X)
	case *ast.ReturnStmt:
		return p.exprs(s.Results)
	case *ast.IfStmt:
		if why := p.stmt(s.Init); why != "" {
			return why
		}
		if why := p.expr(s.Cond); why != "" {
			return why
		}
		if why := p.stmt(s.Body); why != "" || s.Else == nil {
			return why
		}
		return p.stmt(s.Else)
	case *ast.RangeStmt:
		// It ends: Go computes the value once. A range over a number can take
		// for ever. With = a variable can get a slice of the field.
		if s.Tok == token.ASSIGN {
			return "a range that assigns a variable"
		}
		switch u := p.t.info.TypeOf(s.X).Underlying().(type) {
		case *types.Slice, *types.Array, *types.Map:
		case *types.Basic:
			if u.Info()&types.IsString == 0 {
				return "a range"
			}
		default:
			return "a range"
		}
		for _, l := range []ast.Expr{s.Key, s.Value} {
			if l != nil {
				if why := p.local(l); why != "" {
					return why
				}
			}
		}
		if why := p.expr(s.X); why != "" {
			return why
		}
		return p.stmt(s.Body)
	}
	return "a statement that is not in the list of the documentation"
}

// jsonNoError says why a value of the type can be or have an error with code of
// the program, or "". The type error itself is no problem: its values come from
// elsewhere.
func jsonNoError(ty types.Type) string {
	if ty == nil {
		return "a value with no type"
	}
	if tup, ok := ty.(*types.Tuple); ok {
		for v := range tup.Variables() {
			if why := jsonNoError(v.Type()); why != "" {
				return why
			}
		}
		return ""
	}
	if types.Identical(ty, types.Universe.Lookup("error").Type()) {
		return ""
	}
	return jsonNoInterface(ty, map[types.Type]bool{})
}

func jsonNoInterface(ty types.Type, seen map[types.Type]bool) string {
	ty = types.Unalias(ty)
	if seen[ty] {
		return ""
	}
	seen[ty] = true
	if !types.IsInterface(ty) {
		ms := types.NewMethodSet(types.NewPointer(ty))
		for i := range ms.Len() {
			if ms.At(i).Obj().Name() == "Error" {
				return "a value of a type with a method Error"
			}
		}
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return ""
	case *types.Slice:
		return jsonNoInterface(u.Elem(), seen)
	case *types.Array:
		return jsonNoInterface(u.Elem(), seen)
	case *types.Map:
		if why := jsonNoInterface(u.Key(), seen); why != "" {
			return why
		}
		return jsonNoInterface(u.Elem(), seen)
	case *types.Struct:
		for i := range u.NumFields() {
			if why := jsonNoInterface(u.Field(i).Type(), seen); why != "" {
				return why
			}
		}
		return ""
	}
	return "a value of the type " + ty.String()
}

// local says that the target of an assignment is a local variable. A field or an
// element of one is an error.
func (p *jsonPurity) local(e ast.Expr) string {
	id, ok := e.(*ast.Ident)
	if !ok {
		return "an assignment to a part of a variable"
	}
	if v, ok := p.t.info.Uses[id].(*types.Var); ok && isGlobalVar(v) {
		return "the variable " + id.Name + " of a package"
	}
	return ""
}

func (p *jsonPurity) exprs(list []ast.Expr) string {
	for _, e := range list {
		if why := p.expr(e); why != "" {
			return why
		}
	}
	return ""
}

func (p *jsonPurity) expr(e ast.Expr) string {
	if why := jsonNoError(p.t.info.TypeOf(e)); why != "" {
		return why
	}
	if tv := p.t.info.Types[e]; tv.Value != nil || tv.IsNil() {
		return ""
	}
	switch e := e.(type) {
	case *ast.ParenExpr:
		return p.expr(e.X)
	case *ast.Ident:
		if v, ok := p.t.info.Uses[e].(*types.Var); ok && !isGlobalVar(v) {
			return ""
		}
		return "the name " + e.Name + " of a package"
	case *ast.BinaryExpr:
		if why := p.expr(e.X); why != "" {
			return why
		}
		return p.expr(e.Y)
	case *ast.UnaryExpr:
		if e.Op != token.AND && e.Op != token.ARROW {
			return p.expr(e.X)
		}
	case *ast.SelectorExpr:
		sel := p.t.info.Selections[e]
		if sel != nil && sel.Kind() == types.FieldVal && !sel.Indirect() {
			return p.expr(e.X)
		}
	case *ast.IndexExpr:
		switch p.t.info.TypeOf(e.X).Underlying().(type) {
		case *types.Slice, *types.Array, *types.Map, *types.Basic:
			return p.exprs([]ast.Expr{e.X, e.Index})
		}
	case *ast.CompositeLit:
		for _, el := range e.Elts {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				if sysStruct(p.t.info.TypeOf(e)) == nil {
					if why := p.expr(kv.Key); why != "" {
						return why
					}
				}
				el = kv.Value
			}
			if why := p.expr(el); why != "" {
				return why
			}
		}
		return ""
	case *ast.CallExpr:
		if why := p.exprs(e.Args); why != "" {
			return why
		}
		return p.call(e)
	}
	return "an expression that is not in the list of the documentation"
}

func (p *jsonPurity) call(c *ast.CallExpr) string {
	info := p.t.info
	if tv := info.Types[c.Fun]; tv.IsType() {
		if types.IsInterface(tv.Type) {
			return "a conversion to an interface"
		}
		return ""
	}
	switch p.builtin(c) {
	case "":
	case "len", "cap", "min", "max":
		return ""
	case "append":
		if id := identOf(c.Args[0]); id != nil && p.grow[info.Uses[id]] {
			return ""
		}
		return "an append to a slice that can share its elements"
	default:
		return "a call of " + p.builtin(c)
	}
	fn := p.t.callee(c)
	if fn == nil || fn.Pkg() == nil {
		return "a call of a function value"
	}
	if p.t.jsonMarshal(c) {
		if why := jsonPlain(info.TypeOf(c.Args[0]), map[types.Type]bool{}); why != "" {
			return "json.Marshal of " + why
		}
		return ""
	}
	if fn.Pkg() == p.t.pkg {
		if sig := fn.Type().(*types.Signature); sig.Recv() != nil && types.IsInterface(sig.Recv().Type()) {
			return "a call of a method of an interface"
		}
		if s, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
			sel := info.Selections[s]
			if sel == nil || sel.Kind() != types.MethodVal || len(sel.Index()) != 1 {
				return "a call of a method in another form"
			}
			if why := p.expr(s.X); why != "" {
				return why
			}
		}
		return p.fn(fn)
	}
	kind := p.t.sysTextFunc(c)
	if kind == "" || kind == "print" {
		return "a call of " + fn.FullName()
	}
	if strings.HasPrefix(fn.FullName(), "fmt.") {
		// fmt runs the methods of a value.
		for _, a := range c.Args {
			if _, ok := types.Unalias(info.TypeOf(a)).(*types.Basic); !ok {
				return "a call of " + fn.FullName() + " with a value that is no string, number or boolean"
			}
		}
	}
	return ""
}

// jsonPlain says why json.Marshal of a value of the type can run other code, or
// "".
func jsonPlain(ty types.Type, seen map[types.Type]bool) string {
	if hooks := jsonHooksOf(ty); len(hooks) != 0 {
		return "a type with a method " + hooks[0]
	}
	if seen[ty] {
		return "a type with itself in it"
	}
	seen[ty] = true
	defer delete(seen, ty)
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		if u.Info()&(types.IsString|types.IsNumeric|types.IsBoolean) != 0 {
			return ""
		}
	case *types.Slice:
		return jsonPlain(u.Elem(), seen)
	case *types.Array:
		return jsonPlain(u.Elem(), seen)
	case *types.Map:
		if why := jsonPlain(u.Key(), seen); why != "" {
			return why
		}
		return jsonPlain(u.Elem(), seen)
	case *types.Struct:
		for i := range u.NumFields() {
			if why := jsonPlain(u.Field(i).Type(), seen); why != "" {
				return why
			}
		}
		return ""
	}
	return "a value of the type " + ty.String()
}
