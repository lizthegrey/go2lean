package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// The address of a variable that nothing uses again (#1566).
//
//	v := f()             v := f()
//	s.p = &v             vNew := new(T)
//	                     *vNew = v
//	                     s.p = vNew
//
// The two sides do the same in Go: after the statement only the pointer names the
// memory of v, so nobody can see that it is new memory. The model has no address of a
// variable, so the left side is an error. On the right the checks of the pointers see
// what v holds and where vNew goes.
//
// lowerLastAddress makes the right side in the syntax tree, before any analysis. It
// gives a function that takes the change back, or nil if there is none. The caller
// type-checks the files again.
//
// A concurrent program has a rule of its own for &v, a cell that the goroutines share,
// so a function that one can run stays as it is. The body of a trusted function is what
// Go runs, and other checks read it, so it stays too.
//
// Each new node has a position in the statement that it comes from, since many checks
// compare positions to see what comes first.
func lowerLastAddress(pkg *types.Package, info *types.Info, files []*ast.File) (undo func()) {
	system := systemReach(info, files)
	var old []func()
	for _, file := range files {
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body == nil || system[info.Defs[fd.Name]] || docHas(fd.Doc, "//lean:trusted") {
				continue
			}
			names := map[string]bool{}
			ast.Inspect(fd, func(n ast.Node) bool {
				if id, ok := n.(*ast.Ident); ok {
					names[id.Name] = true
				}
				return true
			})
			l := &lastAddress{pkg: pkg, info: info, fd: fd, names: names}
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				switch n := n.(type) {
				case *ast.BlockStmt:
					l.list(&n.List)
				case *ast.CaseClause:
					l.list(&n.Body)
				case *ast.CommClause:
					l.list(&n.Body)
				}
				return true
			})
			old = append(old, l.undo...)
		}
	}
	if len(old) == 0 {
		return nil
	}
	return func() {
		for _, f := range slices.Backward(old) {
			f()
		}
	}
}

// lastAddress makes the change in the function fd.
type lastAddress struct {
	pkg   *types.Package
	info  *types.Info
	fd    *ast.FuncDecl
	names map[string]bool // each name in fd
	uses  map[types.Object][]varUse
	jumps bool // a goto: a statement can run before one that is above it
	undo  []func()
}

// varUse is a use of a variable, with the nodes around it from fd down.
type varUse struct {
	id   *ast.Ident
	path []ast.Node
}

// list changes the statements of list.
func (l *lastAddress) list(list *[]ast.Stmt) {
	var out []ast.Stmt
	changed := false
	for _, s := range *list {
		// v := &x has a name for the pointer already.
		if p, addr := oneAssign(s, token.DEFINE); p != nil && !l.aliases(s)[addr] {
			if id, ok := p.(*ast.Ident); ok && l.info.Defs[id] != nil {
				if v, ty := l.last(addr, s); v != nil && v.Name != id.Name {
					as := s.(*ast.AssignStmt)
					and := addr.Pos()
					r := as.Rhs[0]
					l.undo = append(l.undo, func() { as.Rhs[0] = r })
					as.Rhs[0] = l.newCall(ty, as.TokPos)
					out = append(out, s, l.store(id.Name, v, and))
					changed = true
					continue
				}
			}
		}
		alias := l.aliases(s)
		for _, e := range l.placesOfValues(s) {
			if alias[*e] {
				continue
			}
			v, ty := l.last(*e, s)
			if v == nil {
				continue
			}
			name := v.Name + "New"
			for i := 2; l.names[name] || l.lookup(name, s.Pos()) != nil; i++ {
				name = fmt.Sprintf("%sNew%d", v.Name, i)
			}
			l.names[name] = true
			was, at := *e, s.Pos()
			l.undo = append(l.undo, func() { *e = was })
			*e = &ast.Ident{NamePos: was.Pos(), Name: name}
			out = append(out,
				&ast.AssignStmt{Lhs: []ast.Expr{&ast.Ident{NamePos: at, Name: name}}, TokPos: at, Tok: token.DEFINE, Rhs: []ast.Expr{l.newCall(ty, at)}},
				l.store(name, v, at))
			changed = true
		}
		out = append(out, s)
	}
	if changed {
		was := *list
		l.undo = append(l.undo, func() { *list = was })
		*list = out
	}
}

// aliases gives the values of s that go to a variable of the function which only gives
// the memory: p := &v; p.n++; return p.n. There p is a name of the place v (alias.go),
// and that needs no new memory, so it also works if v holds memory with another name.
func (l *lastAddress) aliases(s ast.Stmt) map[ast.Expr]bool {
	out := map[ast.Expr]bool{}
	add := func(e, value ast.Expr) {
		id, ok := e.(*ast.Ident)
		if !ok {
			return
		}
		o := l.info.Defs[id]
		if o == nil {
			o = l.info.Uses[id]
		}
		v, ok := o.(*types.Var)
		if ok && v.Pos() >= l.fd.Pos() && v.Pos() < l.fd.End() && !l.given(v, map[*types.Var]bool{}) {
			out[value] = true
		}
	}
	switch s := s.(type) {
	case *ast.AssignStmt:
		if len(s.Lhs) == len(s.Rhs) {
			for i, e := range s.Lhs {
				add(e, s.Rhs[i])
			}
		}
	case *ast.DeclStmt:
		if d, ok := s.Decl.(*ast.GenDecl); ok && d.Tok == token.VAR {
			for _, sp := range d.Specs {
				if sp := sp.(*ast.ValueSpec); len(sp.Names) == len(sp.Values) {
					for i, id := range sp.Names {
						add(id, sp.Values[i])
					}
				}
			}
		}
	}
	return out
}

// given tells if the function gives the pointer in v to another place: a result, an
// assignment, a literal or an append. A copy to a variable that is not given is none,
// if the pointer is to memory that can have another name: new memory would be one more.
func (l *lastAddress) given(v *types.Var, seen map[*types.Var]bool) bool {
	if seen[v] {
		return false
	}
	seen[v] = true
	l.find()
	if l.isResult(v) {
		return true
	}
	ptr, _ := v.Type().Underlying().(*types.Pointer)
	holds := ptr != nil && mayShare(ptr.Elem())
	for _, u := range l.uses[v] {
		var e ast.Expr = u.id
		i := len(u.path) - 1
		for ; i > 0; i-- {
			p, ok := u.path[i].(*ast.ParenExpr)
			if !ok {
				break
			}
			e = p
		}
		switch n := u.path[i].(type) {
		case *ast.ReturnStmt, *ast.CompositeLit, *ast.ValueSpec:
			return true
		case *ast.KeyValueExpr:
			if n.Value == e {
				return true
			}
		case *ast.AssignStmt:
			i := slices.Index(n.Rhs, e)
			if i < 0 {
				continue
			}
			if id, ok := n.Lhs[i].(*ast.Ident); ok && holds {
				o := l.info.Defs[id]
				if o == nil {
					o = l.info.Uses[id]
				}
				if q, ok := o.(*types.Var); ok && !isGlobalVar(q) && !l.given(q, seen) {
					continue
				}
			}
			return true
		case *ast.CallExpr:
			if isBuiltinCall(l.info, n, "append") {
				return true
			}
		}
	}
	return false
}

// isResult tells if v is a named result of the function or of a literal in it.
func (l *lastAddress) isResult(v *types.Var) (is bool) {
	ast.Inspect(l.fd, func(n ast.Node) bool {
		if ft, ok := n.(*ast.FuncType); ok && ft.Results != nil && ft.Results.Pos() <= v.Pos() && v.Pos() < ft.Results.End() {
			is = true
		}
		return !is
	})
	return is
}

// newCall gives new(ty) at pos.
func (l *lastAddress) newCall(ty ast.Expr, pos token.Pos) ast.Expr {
	return &ast.CallExpr{Fun: &ast.Ident{NamePos: pos, Name: "new"}, Lparen: pos, Args: []ast.Expr{ty}, Rparen: pos}
}

// store gives *name = v at pos. Its names are one character after pos, since that is
// where the scope of name starts.
func (l *lastAddress) store(name string, v *ast.Ident, pos token.Pos) ast.Stmt {
	return &ast.AssignStmt{Lhs: []ast.Expr{&ast.StarExpr{Star: pos, X: &ast.Ident{NamePos: pos + 1, Name: name}}}, TokPos: pos + 1, Tok: token.ASSIGN,
		Rhs: []ast.Expr{&ast.Ident{NamePos: pos + 1, Name: v.Name}}}
}

// placesOfValues gives the places of the addresses in the values that the statement s
// assigns, also those in a literal and those that an append adds. For a return they are
// only those in a literal: the translator takes return &v itself (returnedAddr).
func (l *lastAddress) placesOfValues(s ast.Stmt) (out []*ast.Expr) {
	var add func(e *ast.Expr)
	add = func(e *ast.Expr) {
		switch x := (*e).(type) {
		case *ast.UnaryExpr:
			if _, ok := x.X.(*ast.CompositeLit); ok && x.Op == token.AND {
				add(&x.X)
				return
			}
			out = append(out, e)
		case *ast.CompositeLit:
			for i := range x.Elts {
				if kv, ok := x.Elts[i].(*ast.KeyValueExpr); ok {
					add(&kv.Value)
				} else {
					add(&x.Elts[i])
				}
			}
		case *ast.CallExpr:
			if isBuiltinCall(l.info, x, "append") {
				for i := 1; i < len(x.Args); i++ {
					add(&x.Args[i])
				}
			}
		}
	}
	all := func(es []ast.Expr) {
		for i := range es {
			add(&es[i])
		}
	}
	switch s := s.(type) {
	case *ast.AssignStmt:
		if s.Tok == token.ASSIGN || s.Tok == token.DEFINE {
			all(s.Rhs)
		}
	case *ast.ReturnStmt:
		for i, r := range s.Results {
			if u, ok := r.(*ast.UnaryExpr); ok {
				if _, lit := u.X.(*ast.CompositeLit); !lit {
					continue
				}
			}
			add(&s.Results[i])
		}
	case *ast.DeclStmt:
		if d, ok := s.Decl.(*ast.GenDecl); ok && d.Tok == token.VAR {
			for _, sp := range d.Specs {
				all(sp.(*ast.ValueSpec).Values)
			}
		}
	}
	return out
}

// last gives v and the syntax of its type if e is &v, v is a variable of the
// function, and in the statement s and after it nothing but e names the memory of v.
func (l *lastAddress) last(e ast.Expr, s ast.Stmt) (*ast.Ident, ast.Expr) {
	and, ok := e.(*ast.UnaryExpr)
	if !ok || and.Op != token.AND {
		return nil, nil
	}
	id, ok := and.X.(*ast.Ident)
	if !ok {
		return nil, nil
	}
	v, ok := l.info.Uses[id].(*types.Var)
	if !ok || v.IsField() || v.Pos() < l.fd.Pos() || v.Pos() >= l.fd.End() {
		return nil, nil
	}
	l.find()
	if l.jumps || holdsNoCopy(v.Type(), 8) || l.isResult(v) { // a return reads a named result
		return nil, nil
	}
	var owner, path []ast.Node // the functions around the declaration, and the nodes around e
	for _, u := range l.uses[v] {
		if u.id == id {
			path = u.path
		}
	}
	for _, n := range path {
		switch n := n.(type) {
		case *ast.FuncDecl, *ast.FuncLit:
			if n.Pos() <= v.Pos() && v.Pos() < n.End() {
				owner = append(owner, n)
			}
		case *ast.ForStmt:
			// Another pass runs the uses above s again, if v is not new in each.
			if v.Pos() < n.Body.Pos() {
				return nil, nil
			}
		case *ast.RangeStmt:
			if v.Pos() < n.Body.Pos() {
				return nil, nil
			}
		}
	}
	if len(owner) == 0 {
		return nil, nil
	}
	for _, u := range l.uses[v] {
		n := 0
		for _, p := range u.path {
			switch p.(type) {
			case *ast.FuncDecl, *ast.FuncLit:
				n++
			}
		}
		if n != len(owner) {
			return nil, nil // a closure can run at any time
		}
		if u.id != id && (u.id.End() > s.Pos() || l.addressed(u)) {
			return nil, nil
		}
	}
	if l.lookup("new", s.Pos()) != types.Universe.Lookup("new") || l.lookup(v.Name(), s.Pos()) != v {
		return nil, nil
	}
	ty := l.typeSyntax(v.Type(), s.Pos())
	if ty == nil {
		return nil, nil
	}
	return id, ty
}

// lookup gives what name means at pos.
func (l *lastAddress) lookup(name string, pos token.Pos) types.Object {
	in := l.pkg.Scope().Innermost(pos)
	if in == nil {
		return nil
	}
	_, o := in.LookupParent(name, pos)
	return o
}

// find sets the uses of each variable of the function.
func (l *lastAddress) find() {
	if l.uses != nil {
		return
	}
	l.uses = map[types.Object][]varUse{}
	var path []ast.Node
	ast.Inspect(l.fd, func(n ast.Node) bool {
		if n == nil {
			path = path[:len(path)-1]
			return true
		}
		switch n := n.(type) {
		case *ast.BranchStmt:
			l.jumps = l.jumps || n.Tok == token.GOTO
		case *ast.Ident:
			if v, ok := l.info.Uses[n].(*types.Var); ok {
				l.uses[v] = append(l.uses[v], varUse{n, slices.Clone(path)})
			}
		}
		path = append(path, n)
		return true
	})
}

// addressed tells if the use u can take the address of the variable or of a part of
// it: &v, &v.f, v[:] of an array, or v.M with a pointer receiver.
func (l *lastAddress) addressed(u varUse) bool {
	var e ast.Expr = u.id
	for _, n := range slices.Backward(u.path) {
		switch n := n.(type) {
		case *ast.ParenExpr:
		case *ast.UnaryExpr:
			return n.Op == token.AND
		case *ast.SliceExpr:
			_, array := l.info.TypeOf(e).Underlying().(*types.Array)
			return n.X == e && array
		case *ast.IndexExpr:
			if _, array := l.info.TypeOf(e).Underlying().(*types.Array); n.X != e || !array {
				return false
			}
		case *ast.SelectorExpr:
			sel := l.info.Selections[n]
			if sel == nil {
				return true
			}
			if sel.Kind() != types.FieldVal {
				_, ptr := l.info.TypeOf(e).Underlying().(*types.Pointer)
				return !ptr && !types.IsInterface(l.info.TypeOf(e)) && ptrMethod(sel.Obj())
			}
			if sel.Indirect() {
				return false // the memory behind a pointer is not in v
			}
		default:
			return false
		}
		e = n.(ast.Expr)
	}
	return false
}

// ptrMethod tells if the method m has a pointer receiver.
func ptrMethod(m types.Object) bool {
	sig, _ := m.Type().(*types.Signature)
	if sig == nil || sig.Recv() == nil {
		return true
	}
	_, ptr := types.Unalias(sig.Recv().Type()).(*types.Pointer)
	return ptr
}

// holdsNoCopy tells if a value of ty can hold a value that Go does not permit to copy
// after a use: a lock, an atomic or a strings.Builder.
func holdsNoCopy(ty types.Type, depth int) bool {
	if depth == 0 {
		return true
	}
	if n, ok := types.Unalias(ty).(*types.Named); ok && n.Obj().Pkg() != nil {
		switch path := n.Obj().Pkg().Path(); {
		case path == "sync", path == "sync/atomic", path == "strings" && n.Obj().Name() == "Builder", n.Obj().Name() == "noCopy":
			return true
		}
	}
	switch u := ty.Underlying().(type) {
	case *types.Struct:
		for f := range u.Fields() {
			if holdsNoCopy(f.Type(), depth-1) {
				return true
			}
		}
	case *types.Array:
		return holdsNoCopy(u.Elem(), depth-1)
	}
	return false
}

// typeSyntax gives syntax that means ty at pos, or nil.
func (l *lastAddress) typeSyntax(ty types.Type, pos token.Pos) ast.Expr {
	id := func(name string) *ast.Ident { return &ast.Ident{NamePos: pos, Name: name} }
	named := func(o *types.TypeName) ast.Expr {
		if o.Pkg() == nil || o.Pkg() == l.pkg {
			if l.lookup(o.Name(), pos) == o {
				return id(o.Name())
			}
			return nil
		}
		for in := l.pkg.Scope().Innermost(pos); in != nil; in = in.Parent() {
			for _, name := range in.Names() {
				if p, ok := in.Lookup(name).(*types.PkgName); ok && p.Imported() == o.Pkg() && l.lookup(name, pos) == p && o.Exported() {
					return &ast.SelectorExpr{X: id(name), Sel: id(o.Name())}
				}
			}
		}
		return nil
	}
	switch ty := ty.(type) {
	case *types.Basic:
		if o, ok := types.Universe.Lookup(ty.Name()).(*types.TypeName); ok {
			return named(o)
		}
	case *types.TypeParam:
		return named(ty.Obj())
	case *types.Alias:
		if ty.TypeArgs().Len() == 0 {
			return named(ty.Obj())
		}
	case *types.Named:
		x := named(ty.Obj())
		if x == nil || ty.TypeArgs().Len() == 0 {
			return x
		}
		var args []ast.Expr
		for a := range ty.TypeArgs().Types() {
			s := l.typeSyntax(a, pos)
			if s == nil {
				return nil
			}
			args = append(args, s)
		}
		if len(args) == 1 {
			return &ast.IndexExpr{X: x, Lbrack: pos, Index: args[0], Rbrack: pos}
		}
		return &ast.IndexListExpr{X: x, Lbrack: pos, Indices: args, Rbrack: pos}
	case *types.Pointer:
		if x := l.typeSyntax(ty.Elem(), pos); x != nil {
			return &ast.StarExpr{Star: pos, X: x}
		}
	case *types.Slice:
		if x := l.typeSyntax(ty.Elem(), pos); x != nil {
			return &ast.ArrayType{Lbrack: pos, Elt: x}
		}
	case *types.Map:
		k, x := l.typeSyntax(ty.Key(), pos), l.typeSyntax(ty.Elem(), pos)
		if k != nil && x != nil {
			return &ast.MapType{Map: pos, Key: k, Value: x}
		}
	}
	return nil
}
