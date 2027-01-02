package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// Tables from a sync.Pool.
//
//	t, ok := tables[0].Get().(*[1024]byte)
//	if !ok {
//		t = new([1024]byte)
//	}
//	clear(t[:])
//	defer tables[0].Put(t)
//
// In the model a Get is an input: it gives nothing, or a table with contents
// that the proof does not know. A Put does nothing. That is what Go does only if
// the memory that a Get gives has no other user, and if it is never a nil
// pointer. It depends on each Put that can reach the pool, also one in a
// function with no contract. So go2lean reads every use of the pool:
//
//   - The pool is a package-level variable, not exported, with no value, of type
//     sync.Pool or an array of them with constant indexes. It is used only by Get
//     and Put, and as an argument &pool of a function that only calls Get on it.
//   - Each Put gives a local variable t that points to numbers and booleans, that
//     has memory from new(T), &T{} or a Get of the same pool, and that is not nil
//     there. Another pool can have a table that something else holds.
//   - Nothing else can hold that memory: t is only indexed, sliced and compared,
//     and given to functions that do not keep it and whose results hold no memory
//     (poolCheck). A function literal, a go statement or a value of the library, such
//     as a bytes.Reader, can read the memory later, so none of them must get it.
//   - A function that gives a table of the pool that it gets does nothing else
//     (plainGetter), because the model of a call of it is only the table.
//   - After a Put nothing uses t. A deferred Put runs after every use of it,
//     because t is in no other defer or go statement and in no function literal.
//
// rewritePools then replaces each Get by a call of poolGet, a function that only
// go2lean has, and each Put by an empty statement. It runs before the analyses
// of the package, so that they see a call that gives new memory.
//
// A Put synchronizes before the Get that gives its table, so a Get is an acquire
// (acquire.go): what another goroutine wrote before the Put can be visible after
// it, with no data race (issue #1924). The program above is the exception
// (hidesGet). A Get may take any pool for an empty one, and after the clear the
// function cannot see which of the two it was. So for each run where only that Get
// orders a write of another goroutine before a read here, there is the run where
// the Get gives nothing and all else is the same, and that run has a data race.

// poolInfo is what rewritePools finds.
type poolInfo struct {
	// of has the pool of each call of poolGet and poolTable, and of each Get that
	// stays as it is.
	of map[*ast.CallExpr]*types.Var
	// why has the reason if a pool has no model.
	why map[*types.Var]string
	// table has the type of the table of each call of poolGet and poolTable.
	table map[*ast.CallExpr]types.Type
	// acquires has the pool, as the Get names it, of each call of poolGet and
	// poolTable that is an acquire.
	acquires map[*ast.CallExpr]ast.Expr
}

// poolCheck is a call that gets the memory of a table of pool in its argument arg.
type poolCheck struct {
	pool *types.Var
	call *ast.CallExpr
	fn   *types.Func
	arg  int
}

func isPoolType(ty types.Type) bool {
	path, name, ptr := sysNamed(ty)
	return path == "sync" && name == "Pool" && !ptr
}

// isPoolVar tells if v is a package-level pool or array of pools.
func isPoolVar(v *types.Var) bool {
	if v == nil || !isGlobalVar(v) {
		return false
	}
	if a, ok := v.Type().Underlying().(*types.Array); ok {
		return isPoolType(a.Elem())
	}
	return isPoolType(v.Type())
}

// poolOf gives the pool that e names: pool, or pools[c] with a constant c.
func (t *translator) poolOf(e ast.Expr) *types.Var {
	e = ast.Unparen(e)
	if ix, ok := e.(*ast.IndexExpr); ok {
		if t.info.Types[ix.Index].Value == nil {
			return nil
		}
		e = ast.Unparen(ix.X)
	}
	id, ok := e.(*ast.Ident)
	if !ok || !isPoolType(t.typeOf(ast.Unparen(e))) && !isPoolArray(t.typeOf(e)) {
		return nil
	}
	v, _ := t.info.Uses[id].(*types.Var)
	if !isPoolVar(v) {
		return nil
	}
	return v
}

func isPoolArray(ty types.Type) bool {
	if ty == nil {
		return false
	}
	a, ok := ty.Underlying().(*types.Array)
	return ok && isPoolType(a.Elem())
}

// poolMethod gives the receiver of a call of the method name of sync.Pool.
func (t *translator) poolMethod(c *ast.CallExpr, name string) ast.Expr {
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != name {
		return nil
	}
	s := t.info.Selections[sel]
	if s == nil || s.Kind() != types.MethodVal || len(s.Index()) != 1 {
		return nil // a promoted method: the pool is a field
	}
	path, typ, _ := sysNamed(s.Recv())
	if path != "sync" || typ != "Pool" {
		return nil
	}
	return sel.X
}

// poolGetOf gives the receiver of the Get in p.Get().(*T).
func (t *translator) poolGetOf(e ast.Expr) (recv ast.Expr, get *ast.CallExpr) {
	ta, ok := ast.Unparen(e).(*ast.TypeAssertExpr)
	if !ok || ta.Type == nil {
		return nil, nil
	}
	c, ok := ast.Unparen(ta.X).(*ast.CallExpr)
	if !ok {
		return nil, nil
	}
	if _, ok := t.typeOf(ta.Type).(*types.Pointer); !ok {
		return nil, nil
	}
	return t.poolMethod(c, "Get"), c
}

// isNewTable tells if e is new(T) or &T{}.
func (t *translator) isNewTable(e ast.Expr) bool {
	switch x := ast.Unparen(e).(type) {
	case *ast.UnaryExpr:
		cl, ok := ast.Unparen(x.X).(*ast.CompositeLit)
		return ok && x.Op == token.AND && cl != nil
	case *ast.CallExpr:
		return isNewOfType(t.info, x)
	}
	return false
}

// poolBody is a function with a use of a pool.
type poolBody struct {
	t      *translator
	fd     *ast.FuncDecl
	parent map[ast.Node]ast.Node
}

func (t *translator) newPoolBody(fd *ast.FuncDecl) *poolBody {
	b := &poolBody{t: t, fd: fd, parent: map[ast.Node]ast.Node{}}
	var stack []ast.Node
	ast.Inspect(fd, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		if len(stack) > 0 {
			b.parent[n] = stack[len(stack)-1]
		}
		stack = append(stack, n)
		return true
	})
	return b
}

// up gives the node around n, without parentheses.
func (b *poolBody) up(n ast.Node) ast.Node {
	p := b.parent[n]
	for {
		q, ok := p.(*ast.ParenExpr)
		if !ok {
			return p
		}
		p = b.parent[q]
	}
}

// loop gives the innermost loop that can run n more than once.
func (b *poolBody) loop(n ast.Node) ast.Node {
	for ; n != nil; n = b.parent[n] {
		switch p := b.parent[n].(type) {
		case *ast.ForStmt:
			if n != ast.Node(p.Init) {
				return p
			}
		case *ast.RangeStmt:
			if n == ast.Node(p.Body) {
				return p
			}
		}
	}
	return nil
}

// uses gives the identifiers of v in the function, its definition too.
func (b *poolBody) uses(v types.Object) (ids []*ast.Ident) {
	ast.Inspect(b.fd, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && (b.t.info.Uses[id] == v || b.t.info.Defs[id] == v) {
			ids = append(ids, id)
		}
		return true
	})
	return ids
}

// span is a part of a body.
type span struct{ from, to token.Pos }

func (s span) has(n ast.Node) bool { return s.from <= n.Pos() && n.End() <= s.to }

// table gives the part of the function where the local variable v is not nil,
// and the reason if go2lean does not know that, or that v has memory of its own
// or from pool. It is nil in a getter, whose parameter is the pool (plainGetter).
func (b *poolBody) table(v, pool *types.Var) (alive span, why string) {
	t := b.t
	const otherPool = "a table from another pool, where something else can hold it"
	defined := false
	for _, id := range b.uses(v) {
		as, ok := b.up(id).(*ast.AssignStmt)
		if !ok {
			if t.info.Defs[id] == v {
				return span{}, "a variable that is not declared with its value by :="
			}
			if rs, ok := b.up(id).(*ast.RangeStmt); ok && ast.Unparen(rs.X) != ast.Expr(id) {
				return span{}, "a variable that a range sets"
			}
			continue
		}
		i := -1
		for j, l := range as.Lhs {
			if ast.Unparen(l) == id {
				i = j
			}
		}
		if i < 0 {
			continue // on the right: use checks it
		}
		if as.Tok != token.DEFINE || t.info.Defs[id] == nil {
			if len(as.Lhs) != len(as.Rhs) || !t.isNewTable(as.Rhs[i]) {
				return span{}, "a variable that gets a value other than new(T) or &T{}"
			}
			continue
		}
		defined = true
		if len(as.Lhs) == len(as.Rhs) {
			if !t.isNewTable(as.Rhs[i]) {
				switch from := t.getterCall(as.Rhs[i]); {
				case from == nil:
					return span{}, "a variable that does not get its value from Get, new(T) or &T{}"
				case from != pool:
					return span{}, otherPool
				}
			}
			alive = span{as.End(), b.fd.End()}
			continue
		}
		recv, _ := t.poolGetOf(as.Rhs[0])
		if recv == nil || i != 0 || len(as.Lhs) != 2 {
			return span{}, "a variable that does not get its value from Get, new(T) or &T{}"
		}
		if pool != nil && t.poolOf(recv) != pool {
			return span{}, otherPool
		}
		if alive = b.afterGet(as, v); alive.to == token.NoPos {
			return span{}, "a variable that can be nil: after t, ok := pool.Get().(*T), write if !ok { t = new(T) }"
		}
	}
	if !defined {
		return span{}, "a variable that is not a local one"
	}
	return alive, ""
}

// afterGet gives the part of the function where v is not nil after the statement
// v, ok := pool.Get().(*T): the block of if v, ok := …; ok { … }, or what
// follows if !ok { v = new(T) } just after the statement.
func (b *poolBody) afterGet(as *ast.AssignStmt, v *types.Var) (none span) {
	t := b.t
	var ok types.Object
	if id, is := as.Lhs[1].(*ast.Ident); is && id.Name != "_" {
		ok = t.info.ObjectOf(id)
	}
	is := func(e ast.Expr, o types.Object) bool {
		id, is := ast.Unparen(e).(*ast.Ident)
		return is && o != nil && t.info.Uses[id] == o
	}
	if s, is2 := b.parent[as].(*ast.IfStmt); is2 {
		if s.Init == ast.Stmt(as) && is(s.Cond, ok) {
			return span{s.Body.Pos(), s.Body.End()}
		}
		return none
	}
	var list []ast.Stmt
	switch p := b.parent[as].(type) {
	case *ast.BlockStmt:
		list = p.List
	case *ast.CaseClause:
		list = p.Body
	}
	for i, s := range list {
		if s != ast.Stmt(as) || i+1 == len(list) {
			continue
		}
		next, is2 := list[i+1].(*ast.IfStmt)
		if !is2 || next.Init != nil || next.Else != nil || len(next.Body.List) != 1 {
			return none
		}
		missing := false
		switch c := ast.Unparen(next.Cond).(type) {
		case *ast.UnaryExpr:
			missing = c.Op == token.NOT && is(c.X, ok)
		case *ast.BinaryExpr:
			missing = c.Op == token.EQL && is(c.X, v) && t.info.Types[c.Y].IsNil()
		}
		set, is2 := next.Body.List[0].(*ast.AssignStmt)
		if !missing || !is2 || set.Tok != token.ASSIGN || len(set.Lhs) != 1 || !is(set.Lhs[0], v) || !t.isNewTable(set.Rhs[0]) {
			return none
		}
		return span{next.End(), b.fd.End()}
	}
	return none
}

// hidesGet tells if the function cannot see if the Get in the statement as gave a
// table, nor what was in it. The statement is t, ok := pool.Get().(*T), with
// if !ok { t = new(T) } or t = &T{} just after it, or t := g(&pool) for a getter g.
// Then comes clear(t[:]), and nothing else uses ok.
func (b *poolBody) hidesGet(as *ast.AssignStmt) bool {
	info := b.t.info
	var list []ast.Stmt
	switch p := b.parent[as].(type) {
	case *ast.BlockStmt:
		list = p.List
	case *ast.CaseClause:
		list = p.Body
	}
	next := slices.Index(list, ast.Stmt(as)) + 1
	id, ok := as.Lhs[0].(*ast.Ident)
	if next == 0 || !ok || as.Tok != token.DEFINE {
		return false
	}
	v, _ := info.ObjectOf(id).(*types.Var)
	if len(as.Lhs) == 2 {
		id, ok := as.Lhs[1].(*ast.Ident)
		if !ok || b.afterGet(as, v).to == token.NoPos {
			return false
		}
		// An element of &T{…} runs only if the pool gave nothing, and it can have an effect or panic.
		set := list[next].(*ast.IfStmt).Body.List[0].(*ast.AssignStmt)
		if addr, ok := ast.Unparen(set.Rhs[0]).(*ast.UnaryExpr); ok && len(ast.Unparen(addr.X).(*ast.CompositeLit).Elts) > 0 {
			return false
		}
		if id.Name != "_" {
			both := span{as.Pos(), list[next].End()}
			for _, u := range b.uses(info.ObjectOf(id)) {
				if !both.has(u) {
					return false
				}
			}
		}
		next++
	}
	if v == nil || next >= len(list) {
		return false
	}
	s, ok := list[next].(*ast.ExprStmt)
	if !ok {
		return false
	}
	c, ok := ast.Unparen(s.X).(*ast.CallExpr)
	if !ok || !isBuiltinCall(info, c, "clear") {
		return false
	}
	all, ok := ast.Unparen(c.Args[0]).(*ast.SliceExpr)
	if !ok || all.Low != nil || all.High != nil || all.Max != nil {
		return false
	}
	t, ok := ast.Unparen(all.X).(*ast.Ident)
	return ok && info.Uses[t] == v
}

// use gives the reason if the use id of the table v can give its memory another
// name, and the call that gets it.
func (b *poolBody) use(id *ast.Ident) (check *poolCheck, why string) {
	t := b.t
	const other = "a table that the function uses in another way than t[i], t[a:b] in a call, a range, a comparison or an argument"
	var e ast.Expr = id
	if star, ok := b.up(id).(*ast.StarExpr); ok {
		// *t = T{}, x := *t, and (*t)[i], which go2lean writes for t[i].
		if as, ok := b.up(star).(*ast.AssignStmt); ok && len(as.Lhs) == len(as.Rhs) {
			return nil, ""
		}
		e = star
	}
	switch p := b.up(e).(type) {
	case *ast.AssignStmt:
		for _, l := range p.Lhs {
			if ast.Unparen(l) == e {
				return nil, "" // table checks the value
			}
		}
		return nil, other
	case *ast.BinaryExpr:
		return nil, "" // t == nil
	case *ast.RangeStmt:
		if ast.Unparen(p.X) != e {
			return nil, other
		}
		return nil, "" // the elements are numbers, or arrays and structs of them
	case *ast.IndexExpr:
		if ast.Unparen(p.X) != e {
			return nil, other
		}
		if _, basic := t.typeOf(p).Underlying().(*types.Basic); !basic {
			return nil, other
		}
		switch u := b.up(p).(type) {
		case *ast.UnaryExpr:
			if u.Op == token.AND {
				return nil, other
			}
		case *ast.SelectorExpr:
			return nil, "a table with a method of t[i], which can get &t[i]"
		}
		return nil, ""
	case *ast.SliceExpr:
		if ast.Unparen(p.X) != e {
			return nil, other
		}
		e = p
	}
	switch p := b.up(e).(type) {
	case *ast.RangeStmt:
		if _, basic := t.typeOf(e).Underlying().(*types.Slice); basic && ast.Unparen(p.X) == e {
			return nil, ""
		}
	case *ast.CallExpr:
		arg := -1
		for i, a := range p.Args {
			if ast.Unparen(a) == e {
				arg = i
			}
		}
		if arg < 0 {
			return nil, other
		}
		if fun, ok := ast.Unparen(p.Fun).(*ast.Ident); ok {
			if bi, ok := t.info.Uses[fun].(*types.Builtin); ok {
				switch bi.Name() {
				case "len", "cap", "clear", "copy":
					return nil, ""
				}
				return nil, other
			}
		}
		if t.info.Types[p.Fun].IsType() {
			return nil, other
		}
		fn := t.callee(p)
		if fn == nil || fn.Pkg() == nil || fn.Pkg() != t.pkg && !t.isDep(fn.Pkg()) {
			return nil, "a table given to a function that go2lean does not follow"
		}
		sig := fn.Type().(*types.Signature)
		if sig.Recv() != nil {
			if types.IsInterface(sig.Recv().Type()) {
				return nil, "a table given to a method of an interface"
			}
			arg++
		}
		for r := range sig.Results().Variables() {
			if !holdsNoMemory(r.Type()) {
				return nil, "a table given to " + fn.Name() + ", whose result can hold its memory"
			}
		}
		return &poolCheck{call: p, fn: fn, arg: arg}, ""
	}
	return nil, other
}

// holdsNoMemory tells if a value of type ty is numbers, booleans and strings.
func holdsNoMemory(ty types.Type) bool {
	if b, ok := ty.Underlying().(*types.Basic); ok && b.Info()&types.IsString != 0 {
		return true
	}
	return noPointer(ty)
}

// put gives the reason if the table that the call c of Put gives to pool can
// have another user, and the calls that get its memory.
func (b *poolBody) put(c *ast.CallExpr, pool *types.Var) (checks []poolCheck, why string) {
	t := b.t
	id, ok := ast.Unparen(c.Args[0]).(*ast.Ident)
	if !ok {
		return nil, "a Put of a value that is not a local variable"
	}
	v, ok := t.info.Uses[id].(*types.Var)
	if !ok || isGlobalVar(v) {
		return nil, "a Put of a value that is not a local variable"
	}
	ptr, ok := v.Type().(*types.Pointer)
	if !ok || !noPointer(ptr.Elem()) {
		return nil, "a Put of a value that is not a pointer to numbers and booleans"
	}
	stmt := b.parent[c]
	deferred := false
	switch stmt.(type) {
	case *ast.ExprStmt:
	case *ast.DeferStmt:
		deferred = true
	default:
		return nil, "a Put in a go statement"
	}
	alive, why := b.table(v, pool)
	if why != "" {
		return nil, "a Put of " + why
	}
	if !alive.has(c) {
		return nil, "a Put of a variable that can be nil there"
	}
	var def ast.Node
	for _, u := range b.uses(v) {
		if t.info.Defs[u] == v {
			def = u
		}
	}
	if def == nil || b.loop(def) != b.loop(c) {
		return nil, "a Put in a loop of a table that is from outside the loop"
	}
	for _, u := range b.uses(v) {
		for n := b.parent[u]; n != nil; n = b.parent[n] {
			switch n.(type) {
			case *ast.FuncLit:
				return nil, "a Put of a table that a function literal uses"
			case *ast.DeferStmt, *ast.GoStmt:
				if n != stmt {
					return nil, "a Put of a table that another defer or go statement uses"
				}
			}
		}
		if u == id {
			continue
		}
		if !deferred && u.Pos() > c.Pos() {
			return nil, "a use of a table after its Put"
		}
		check, why := b.use(u)
		if why != "" {
			return nil, "a Put of " + why
		}
		if check != nil {
			checks = append(checks, *check)
		}
	}
	return checks, ""
}

// onlyGets tells if the function fn uses its parameter i only as p.Get().
func (t *translator) onlyGets(fn *types.Func, i int) bool {
	fd := t.declOf(fn)
	if fd == nil || fd.Body == nil || fd.Recv != nil {
		return false
	}
	ps := fn.Origin().Type().(*types.Signature).Params()
	if i >= ps.Len() || fn.Type().(*types.Signature).Variadic() {
		return false
	}
	b := t.newPoolBody(fd)
	for _, id := range b.uses(ps.At(i)) {
		if t.info.Defs[id] != nil {
			continue
		}
		sel, ok := b.up(id).(*ast.SelectorExpr)
		if !ok {
			return false
		}
		c, ok := b.up(sel).(*ast.CallExpr)
		if !ok || t.poolMethod(c, "Get") == nil {
			return false
		}
	}
	return true
}

// plainGetter tells if the function fd, with one parameter, does nothing but get
// tables from that parameter, make new ones, and choose one with if. The model of
// a call of it has no other effect, and no panic.
func (t *translator) plainGetter(fd *ast.FuncDecl) bool {
	good := true
	local := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		if !ok {
			return false
		}
		v, _ := t.info.ObjectOf(id).(*types.Var)
		return id.Name == "_" || v != nil && !isGlobalVar(v)
	}
	param := t.info.Defs[fd.Name].Type().(*types.Signature).Params().At(0)
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if e, ok := n.(ast.Expr); ok && (t.info.Types[e].IsType() || t.info.Types[e].Value != nil) {
			return false
		}
		switch n := n.(type) {
		case nil, *ast.BlockStmt, *ast.IfStmt, *ast.ReturnStmt, *ast.Ident, *ast.ParenExpr, *ast.CompositeLit:
		case *ast.AssignStmt:
			for _, l := range n.Lhs {
				good = good && local(l)
			}
			if n.Tok != token.ASSIGN && n.Tok != token.DEFINE {
				good = false
			}
			if len(n.Lhs) == 2 && len(n.Rhs) == 1 {
				// t, ok := p.Get().(*T): with one result it can panic.
				recv, _ := t.poolGetOf(n.Rhs[0])
				id, ok := recv.(*ast.Ident)
				good = good && ok && t.info.Uses[id] == param
				return false
			}
		case *ast.UnaryExpr:
			good = good && (n.Op == token.AND || n.Op == token.NOT)
		case *ast.BinaryExpr:
			good = good && (n.Op == token.EQL || n.Op == token.NEQ) && t.info.Types[n.Y].IsNil()
		case *ast.CallExpr:
			good = good && t.isNewTable(n)
		default:
			good = false
		}
		return good
	})
	return good
}

// getterCall gives the pool of a call g(&pool) of a function with one parameter
// that gives a table from it, or a new one: each return is new(T), &T{}, or a
// variable from a Get that is not nil and that the function only returns.
func (t *translator) getterCall(e ast.Expr) *types.Var {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || len(c.Args) != 1 {
		return nil
	}
	fn := t.callee(c)
	if fn == nil || fn.Pkg() != t.pkg {
		return nil
	}
	addr, ok := ast.Unparen(c.Args[0]).(*ast.UnaryExpr)
	if !ok || addr.Op != token.AND {
		return nil
	}
	pool := t.poolOf(addr.X)
	fd := t.declOf(fn)
	if pool == nil || !t.onlyGets(fn, 0) || fn.Type().(*types.Signature).Results().Len() != 1 || !t.plainGetter(fd) {
		return nil
	}
	b := t.newPoolBody(fd)
	good, returns := true, 0
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.ReturnStmt:
			returns++
			if len(n.Results) != 1 {
				good = false
				return false
			}
			if t.isNewTable(n.Results[0]) {
				return false
			}
			id, ok := ast.Unparen(n.Results[0]).(*ast.Ident)
			if !ok {
				good = false
				return false
			}
			v, _ := t.info.Uses[id].(*types.Var)
			if v == nil || isGlobalVar(v) {
				good = false
				return false
			}
			alive, why := b.table(v, nil)
			if why != "" || !alive.has(n) {
				good = false
				return false
			}
			for _, u := range b.uses(v) {
				if _, ret := b.up(u).(*ast.ReturnStmt); !ret {
					if check, why := b.use(u); why != "" || check != nil {
						good = false
					}
				}
			}
			return false
		}
		return good
	})
	if !good || returns == 0 {
		return nil
	}
	return pool
}

// findPools reads every use of each pool of the package.
func (t *translator) findPools() {
	p := &poolInfo{of: map[*ast.CallExpr]*types.Var{}, why: map[*types.Var]string{}, table: map[*ast.CallExpr]types.Type{}, acquires: map[*ast.CallExpr]ast.Expr{}}
	t.pools = p
	var checks []poolCheck
	any := false
	for _, n := range t.pkg.Scope().Names() {
		v, ok := t.pkg.Scope().Lookup(n).(*types.Var)
		if !ok || !isPoolVar(v) {
			continue
		}
		any = true
		if v.Exported() {
			p.why[v] = "the pool " + n + " is exported, so another package can put a table in it"
		}
	}
	if !any {
		t.pools = nil
		return
	}
	reject := func(v *types.Var, at ast.Node, what string) {
		if p.why[v] == "" {
			p.why[v] = fmt.Sprintf("line %d has %s", t.fset.Position(at.Pos()).Line, what)
		}
	}
	for _, file := range t.files {
		for _, d := range file.Decls {
			fd, isFunc := d.(*ast.FuncDecl)
			if !isFunc {
				gd, ok := d.(*ast.GenDecl)
				if !ok {
					continue
				}
				ast.Inspect(gd, func(n ast.Node) bool {
					switch n := n.(type) {
					case *ast.ValueSpec:
						for _, id := range n.Names {
							if v, _ := t.info.Defs[id].(*types.Var); isPoolVar(v) && len(n.Values) > 0 {
								reject(v, n, "a value for the pool "+id.Name)
							}
						}
					case *ast.Ident:
						if v, _ := t.info.Uses[n].(*types.Var); isPoolVar(v) {
							reject(v, n, "a use of the pool "+n.Name+" in the value of a variable")
						}
					}
					return true
				})
				continue
			}
			if fd.Body == nil {
				continue
			}
			var b *poolBody
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				id, ok := n.(*ast.Ident)
				if !ok {
					return true
				}
				v, _ := t.info.Uses[id].(*types.Var)
				if !isPoolVar(v) {
					return true
				}
				if b == nil {
					b = t.newPoolBody(fd)
				}
				// place is pool, or pools[c].
				var place ast.Expr = id
				if ix, ok := b.up(id).(*ast.IndexExpr); ok && ast.Unparen(ix.X) == ast.Expr(id) {
					place = ix
				}
				if t.poolOf(place) != v {
					reject(v, id, "an index of the pools "+id.Name+" that is not constant")
					return true
				}
				switch u := b.up(place).(type) {
				case *ast.SelectorExpr:
					c, ok := b.up(u).(*ast.CallExpr)
					if ok && t.poolMethod(c, "Get") != nil {
						p.of[c] = v
						return true
					}
					if ok && ast.Unparen(c.Fun) == ast.Expr(u) && t.poolMethod(c, "Put") != nil {
						cs, why := b.put(c, v)
						if why == "" && jumpsBack(fd.Body) {
							why = "a Put in a function with a label"
						}
						if why != "" {
							reject(v, c, why)
						}
						for _, c := range cs {
							c.pool = v
							checks = append(checks, c)
						}
						return true
					}
				case *ast.UnaryExpr:
					if c, ok := b.up(u).(*ast.CallExpr); ok && u.Op == token.AND {
						if fn := t.callee(c); fn != nil && fn.Pkg() == t.pkg {
							for i, a := range c.Args {
								if ast.Unparen(a) == ast.Expr(u) && t.onlyGets(fn, i) {
									return true
								}
							}
						}
					}
				}
				reject(v, id, "a use of the pool "+id.Name+" that is not Get, Put or an argument of a function that only calls Get on it")
				return true
			})
		}
	}
	if len(checks) == 0 {
		return
	}
	// The answer must be known before the first rewrite. The later analyses start
	// again from the new bodies, so this one runs on a copy of the translator.
	before := *t
	before.findParamUses()
	for _, c := range checks {
		// All of a table is numbers, so a number at an offset in it is never an address.
		use := before.paramUse(c.fn, c.arg)
		if use&usedHook != 0 && c.fn.Pkg() != t.pkg {
			use |= before.hookUse(nil, allParams(c.fn.Signature())[c.arg].Type())
		}
		switch use := use &^ (usedWrite | usedOffset | usedHook); {
		case use == usedHeld:
			reject(c.pool, c.call, "a call that gives a table to "+c.fn.Name()+", where a function literal, a go statement or the library can still have it later")
		case use != 0:
			reject(c.pool, c.call, "a call that gives a table to "+c.fn.Name()+", which can keep it")
		}
	}
}

// jumpsBack tells if the body has a label: a jump to one can run a Put again.
func jumpsBack(body *ast.BlockStmt) (found bool) {
	ast.Inspect(body, func(n ast.Node) bool {
		if _, ok := n.(*ast.LabeledStmt); ok {
			found = true
		}
		return !found
	})
	return found
}

// rewritePools replaces the uses of the pools that have a model.
func (t *translator) rewritePools() {
	t.findPools()
	p := t.pools
	if p == nil {
		return
	}
	t.eachFunc(func(fd *ast.FuncDecl, _ *types.Func) {
		if fd.Body == nil {
			return
		}
		stmts := func(list []ast.Stmt) {
			for i, s := range list {
				var c *ast.CallExpr
				switch s := s.(type) {
				case *ast.ExprStmt:
					c, _ = ast.Unparen(s.X).(*ast.CallExpr)
				case *ast.DeferStmt:
					c = s.Call
				}
				if c == nil {
					continue
				}
				if recv := t.poolMethod(c, "Put"); recv != nil {
					if v := t.poolOf(recv); v != nil && p.why[v] == "" {
						list[i] = &ast.EmptyStmt{Semicolon: s.Pos(), Implicit: true}
					}
				}
			}
		}
		var b *poolBody
		// set puts the call of name in the place of the Get of pool in as.
		set := func(as *ast.AssignStmt, name string, pool ast.Expr, v *types.Var, res ...types.Type) {
			if b == nil {
				b = t.newPoolBody(fd)
			}
			hidden := b.hidesGet(as)
			as.Rhs[0] = t.poolCall(name, as.Rhs[0], v, res...)
			if !hidden {
				p.acquires[as.Rhs[0].(*ast.CallExpr)] = pool
			}
		}
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.BlockStmt:
				stmts(n.List)
			case *ast.CaseClause:
				stmts(n.Body)
			case *ast.CommClause:
				stmts(n.Body)
			case *ast.AssignStmt:
				if len(n.Rhs) != 1 {
					return true
				}
				if recv, _ := t.poolGetOf(n.Rhs[0]); recv != nil && len(n.Lhs) == 2 {
					ptr := t.typeOf(ast.Unparen(n.Rhs[0]).(*ast.TypeAssertExpr).Type)
					if v := t.poolOf(recv); v != nil && p.why[v] == "" && isTable(ptr) {
						set(n, "poolGet", recv, v, ptr, types.Typ[types.Bool])
					}
				} else if v := t.getterCall(n.Rhs[0]); v != nil && len(n.Lhs) == 1 && p.why[v] == "" && isTable(t.typeOf(n.Rhs[0])) {
					arg := ast.Unparen(n.Rhs[0]).(*ast.CallExpr).Args[0]
					set(n, "poolTable", ast.Unparen(arg).(*ast.UnaryExpr).X, v, t.typeOf(n.Rhs[0]))
				}
			}
			return true
		})
	})
}

// poolsWithModel tells if vs declares only pools that have a model.
func (t *translator) poolsWithModel(vs *ast.ValueSpec) bool {
	for _, n := range vs.Names {
		v, _ := t.info.Defs[n].(*types.Var)
		if t.pools == nil || !isPoolVar(v) || t.pools.why[v] != "" {
			return false
		}
	}
	return true
}

// isPoolCall tells if e is a call that rewritePools made: its first result is new
// memory.
func (t *translator) isPoolCall(e ast.Expr) bool {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	return ok && t.pools != nil && t.pools.table[c] != nil
}

// isTable tells if ty is a pointer to an array of numbers or booleans.
func isTable(ty types.Type) bool {
	ptr, ok := ty.(*types.Pointer)
	if !ok {
		return false
	}
	a, ok := ptr.Elem().Underlying().(*types.Array)
	if !ok {
		return false
	}
	b, ok := a.Elem().Underlying().(*types.Basic)
	return ok && noPointer(b)
}

// poolCall makes a call of a function of package sync that only go2lean has, with
// no arguments and the results res, in the place of the expression old.
func (t *translator) poolCall(name string, old ast.Expr, v *types.Var, res ...types.Type) ast.Expr {
	pool := v.Type()
	if a, ok := pool.Underlying().(*types.Array); ok {
		pool = a.Elem()
	}
	pkg := pool.(*types.Named).Obj().Pkg()
	var vars []*types.Var
	for _, r := range res {
		vars = append(vars, types.NewVar(old.Pos(), pkg, "", r))
	}
	sig := types.NewSignatureType(nil, nil, nil, nil, types.NewTuple(vars...), false)
	fun := &ast.Ident{NamePos: old.Pos(), Name: name}
	t.info.Uses[fun] = types.NewFunc(old.Pos(), pkg, name, sig)
	t.info.Types[fun] = types.TypeAndValue{Type: sig}
	c := &ast.CallExpr{Fun: fun, Lparen: old.Pos(), Rparen: old.End() - 1}
	tv := t.info.Types[old]
	if tv.Type = sig.Results(); len(res) == 1 {
		tv.Type = res[0]
	}
	t.info.Types[c] = tv
	t.pools.of[c] = v
	t.pools.table[c] = res[0]
	return c
}

// poolTerm gives the model of a call of poolGet or poolTable.
func (f *funcCtx) poolTerm(c *ast.CallExpr, name string) string {
	a := f.t.pools.table[c].(*types.Pointer).Elem().Underlying().(*types.Array)
	return fmt.Sprintf("Std.%s (α := %s) %d", name, f.t.leanType(a.Elem(), c), a.Len())
}

// checkPools records an error for each Get in the body from a pool that has no
// model.
func (f *funcCtx) checkPools() {
	t := f.t
	if t.pools == nil {
		return
	}
	seen := map[*types.Var]bool{}
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		v := t.pools.of[c]
		if v == nil || seen[v] {
			return true
		}
		why := t.pools.why[v]
		if why == "" && t.pools.table[c] == nil {
			why = "this Get is not t, ok := " + v.Name() + ".Get().(*T), with T an array of numbers"
		}
		if why != "" {
			seen[v] = true
			t.unsupportedFix(c, "a table from the pool "+v.Name(),
				"a table from the pool "+v.Name()+": go2lean must see that nothing else uses its memory, and "+why,
				"See \"Tables from a sync.Pool\" in docs/subset.md for the uses that it knows, or put the Get in a //lean:trusted function.")
		}
		return true
	})
}
