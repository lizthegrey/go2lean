package translate

import (
	"cmp"
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"maps"
	"reflect"
	"slices"
	"strconv"
	"sync"
)

// A node in a node (#1850): the root of a linked list, that the code only uses by its
// address and its fields.
//
//	//lean:heap                    //lean:heap
//	type list struct {             type list struct {
//		root node                      root *node
//	}                              }
//	new(list)                      &list{root: &node{}}
//	&l.root                        l.root
//	l.root.next                    l.root.next
//
// The two sides do the same in Go. On the left, &l.root is one address for the whole life
// of l. On the right, root gets a new node when l is made, and nothing sets it after that,
// so it is one address too, and no other list has it. If l is nil, both panic.
//
// That needs all uses of list and of root to be known. So lowerInnerNodes makes the change
// only if each of them has a form that it knows (innerUses): a new way to make a list, or to
// copy one, is an error, and not a list with no root.
//
// The caller type-checks the files again. A contract is read later, and gets the same change
// (innerNodes.contract).

// innerNodes is what lowerInnerNodes found.
type innerNodes struct {
	// pkg is the package before the change, for the contracts, and info has its types.
	pkg  *types.Package
	info *types.Info
	// owner gives the type of pkg that has the field, for each field that became a pointer.
	owner map[*types.Var]*types.TypeName
	// holders are these types, with the indexes of the fields.
	holders map[*types.TypeName][]int
	// why says for a marked type with a node in it why the field is not a pointer.
	why map[string]string
}

// lowerInnerNodes makes a pointer of each node in a node, and gives the function that takes
// the change back for the error of the type check. The function is nil if nothing changed.
func lowerInnerNodes(fset *token.FileSet, pkg *types.Package, info *types.Info, files []*ast.File) (*innerNodes, func(error)) {
	in := &innerNodes{pkg: pkg, info: info, owner: map[*types.Var]*types.TypeName{}, holders: map[*types.TypeName][]int{}, why: map[string]string{}}
	specs := markedStructs(info, files)
	nodeOf := func(ty types.Type) *types.TypeName {
		if n, ok := types.Unalias(ty).(*types.Named); ok && specs[n.Obj()] != nil {
			return n.Obj()
		}
		return nil
	}
	u := &innerUses{info: info, owner: map[*types.Var]*types.TypeName{}, holders: map[*types.TypeName][]int{}, why: map[*types.TypeName]string{}}
	u.fail = func(tn *types.TypeName, at token.Pos, what string) {
		if u.why[tn] == "" {
			u.why[tn] = fmt.Sprintf("line %d: %s", fset.Position(at).Line, what)
		}
	}
	for tn := range specs {
		st := tn.Type().Underlying().(*types.Struct)
		for i := range st.NumFields() {
			if f := st.Field(i); nodeOf(f.Type()) != nil {
				u.owner[f] = tn
				u.holders[tn] = append(u.holders[tn], i)
			}
		}
	}
	if len(u.holders) == 0 {
		return nil, nil
	}
	for tn, fields := range u.holders {
		for _, i := range fields {
			f := tn.Type().Underlying().(*types.Struct).Field(i)
			if f.Embedded() {
				u.fail(tn, f.Pos(), "an embedded field")
			}
			if u.holders[nodeOf(f.Type())] != nil {
				u.fail(tn, f.Pos(), "a node in a node in a node")
			}
		}
	}
	for _, f := range files {
		// These see the struct itself, and not only its fields.
		for _, i := range f.Imports {
			if p, _ := strconv.Unquote(i.Path.Value); p == "unsafe" || p == "reflect" {
				for tn := range u.holders {
					u.fail(tn, i.Pos(), "the package imports "+p)
				}
			}
		}
		u.scan(f)
	}
	for _, id := range slices.SortedFunc(maps.Keys(info.Instances), func(a, b *ast.Ident) int { return cmp.Compare(a.Pos(), b.Pos()) }) {
		for a := range info.Instances[id].TypeArgs.Types() {
			u.typeArg(a, id.Pos())
		}
	}
	for tn := range u.holders {
		if u.why[tn] != "" {
			in.why[tn.Name()] = u.why[tn]
		}
	}
	var undo []func()
	for tn, st := range specs {
		if u.holders[tn] == nil || u.why[tn] != "" {
			continue
		}
		for _, f := range st.Fields.List {
			if ty := f.Type; nodeOf(info.TypeOf(ty)) != nil {
				f.Type = &ast.StarExpr{Star: ty.Pos(), X: ty}
				undo = append(undo, func() { f.Type = ty })
			}
		}
		in.holders[tn] = u.holders[tn]
		for _, i := range u.holders[tn] {
			in.owner[tn.Type().Underlying().(*types.Struct).Field(i)] = tn
		}
	}
	for _, e := range u.edits {
		if u.why[e.tn] == "" {
			undo = append(undo, e.put())
		}
	}
	if len(undo) == 0 {
		return in, nil
	}
	return in, func(err error) {
		for _, f := range slices.Backward(undo) {
			f()
		}
		for tn := range in.holders {
			in.why[tn.Name()] = "the code with a pointer does not type-check: " + err.Error()
		}
		in.owner, in.holders = nil, nil
	}
}

// markedStructs gives the struct types of the files with //lean:heap, before a translator
// marks them.
func markedStructs(info *types.Info, files []*ast.File) map[*types.TypeName]*ast.StructType {
	out := map[*types.TypeName]*ast.StructType{}
	for _, f := range files {
		for _, d := range f.Decls {
			g, ok := d.(*ast.GenDecl)
			if !ok {
				continue
			}
			for _, s := range g.Specs {
				if ts, ok := s.(*ast.TypeSpec); ok && (docHas(ts.Doc, "//lean:heap") || ts.Doc == nil && len(g.Specs) == 1 && docHas(g.Doc, "//lean:heap")) {
					tn, _ := info.Defs[ts.Name].(*types.TypeName)
					if st, ok := ts.Type.(*ast.StructType); ok && tn != nil {
						out[tn] = st
					}
				}
			}
		}
	}
	return out
}

// innerUses finds the uses of the types with a node in them, and of these nodes.
type innerUses struct {
	info *types.Info
	// owner gives the type that has the field.
	owner map[*types.Var]*types.TypeName
	// holders are the types with a node in them, with the indexes of these fields.
	holders map[*types.TypeName][]int
	// why says what the change does not know of a type.
	why map[*types.TypeName]string
	// fail sets why.
	fail func(tn *types.TypeName, at token.Pos, what string)
	// edits are the changes of the expressions, if why stays empty.
	edits []innerEdit
}

// An innerEdit is a change of an expression for the type tn. put gives the function that
// takes it back.
type innerEdit struct {
	tn  *types.TypeName
	put func() func()
}

// edit adds the change of the child old of parent.
func (u *innerUses) edit(tn *types.TypeName, parent ast.Node, old, new ast.Expr) {
	u.edits = append(u.edits, innerEdit{tn, func() func() {
		replaceExpr(parent, old, new)
		return func() { replaceExpr(parent, new, old) }
	}})
}

// holder gives the type with a node in it if ty is one.
func (u *innerUses) holder(ty types.Type) *types.TypeName {
	if ty == nil {
		return nil
	}
	if n, ok := types.Unalias(ty).(*types.Named); ok && u.holders[n.Obj()] != nil {
		return n.Obj()
	}
	return nil
}

// scan looks at each expression in root, which is not one itself.
func (u *innerUses) scan(root ast.Node) {
	var stack []ast.Node // from root to n
	// outer gives the first node around stack[i] that is not a parenthesis, its index, and
	// the expression in it that has stack[i] in it.
	outer := func(i int) (ast.Node, int, ast.Node) {
		child := stack[i]
		for i--; i >= 0; i-- {
			if _, ok := stack[i].(*ast.ParenExpr); !ok {
				return stack[i], i, child
			}
			child = stack[i]
		}
		return nil, -1, child
	}
	ast.Inspect(root, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		e, ok := n.(ast.Expr)
		if _, paren := e.(*ast.ParenExpr); !ok || paren {
			return true // the expression in the parentheses has the same use
		}
		p, at, child := outer(len(stack) - 1)
		if sel, ok := e.(*ast.SelectorExpr); ok {
			u.field(sel, p, stack[:max(at, 0)])
		}
		tv := u.info.Types[e]
		if lit, ok := e.(*ast.CompositeLit); ok && lit.Type == nil && tv.Type != nil {
			// The {…} of []*list{{…}} can have the type of the pointer.
			ty := tv.Type
			if ptr, ok := ty.Underlying().(*types.Pointer); ok {
				ty = ptr.Elem()
			}
			if tn := u.holder(ty); tn != nil {
				u.fail(tn, e.Pos(), "a literal of "+tn.Name()+" with no type")
			}
			return true
		}
		tn := u.holder(tv.Type)
		if tn == nil {
			return true
		}
		if tv.IsType() {
			u.typ(tn, e, p, child, stack[:max(at, 0)])
			return true
		}
		switch e := e.(type) {
		case *ast.CompositeLit:
			if amp, ok := p.(*ast.UnaryExpr); ok && amp.Op == token.AND {
				u.literal(tn, e, tv.Type)
				return true
			}
		case *ast.StarExpr:
			if sel, ok := p.(*ast.SelectorExpr); ok && sel.X == child {
				if s := u.info.Selections[sel]; s != nil && s.Kind() == types.FieldVal {
					return true // (*l).root
				}
			}
		}
		u.fail(tn, e.Pos(), "a value of "+tn.Name())
		return true
	})
}

// field looks at x.root in the node p, which has the nodes of around it.
func (u *innerUses) field(sel *ast.SelectorExpr, p ast.Node, around []ast.Node) {
	s := u.info.Selections[sel]
	if s == nil || s.Kind() != types.FieldVal {
		return
	}
	f := s.Obj().(*types.Var).Origin()
	tn := u.owner[f]
	if tn == nil {
		return
	}
	switch p := p.(type) {
	case *ast.UnaryExpr:
		if p.Op == token.AND {
			u.edit(tn, around[len(around)-1], p, sel)
			return
		}
	case *ast.SelectorExpr:
		return // x.root.f, and x.root.M(), where the method gets the same node
	}
	u.fail(tn, sel.Pos(), "a use of "+f.Name()+" that is not its address and not a field of it")
}

// typ looks at e, which names the type tn. It is child in the node p, without the
// parentheses, and around has the nodes around p.
func (u *innerUses) typ(tn *types.TypeName, e ast.Expr, p, child ast.Node, around []ast.Node) {
	switch p := p.(type) {
	case *ast.StarExpr:
		return
	case *ast.CompositeLit:
		if p.Type == child {
			return // the literal itself has the rule
		}
	case *ast.IndexExpr:
		if p.X == child {
			return // list of list[T]
		}
	case *ast.IndexListExpr:
		if p.X == child {
			return
		}
	case *ast.CallExpr:
		if isBuiltinCall(u.info, p, "new") && len(p.Args) == 1 && p.Args[0] == child {
			lit := &ast.CompositeLit{Type: e, Lbrace: p.Lparen, Rbrace: p.Rparen}
			lit.Elts = u.nodes(tn, u.info.TypeOf(e), p.Rparen)
			u.edit(tn, around[len(around)-1], p, &ast.UnaryExpr{OpPos: p.Pos(), Op: token.AND, X: lit})
			return
		}
	}
	u.fail(tn, e.Pos(), "the type "+tn.Name()+" with no pointer")
}

// literal gives the literal lit of the type ty a new node for each node in it.
func (u *innerUses) literal(tn *types.TypeName, lit *ast.CompositeLit, ty types.Type) {
	for _, x := range lit.Elts {
		kv, ok := x.(*ast.KeyValueExpr)
		if !ok {
			u.fail(tn, x.Pos(), "a literal of "+tn.Name()+" with no names of the fields")
			return
		}
		if f, _ := u.info.Uses[kv.Key.(*ast.Ident)].(*types.Var); f != nil && u.owner[f.Origin()] != nil {
			u.fail(tn, x.Pos(), "a literal of "+tn.Name()+" that sets "+f.Name())
			return
		}
	}
	nodes := u.nodes(tn, ty, lit.Rbrace)
	u.edits = append(u.edits, innerEdit{tn, func() func() {
		old := lit.Elts
		lit.Elts = append(slices.Clip(old), nodes...)
		return func() { lit.Elts = old }
	}})
}

// nodes gives root: &node{} for each node in the type ty of tn, at the position pos.
func (u *innerUses) nodes(tn *types.TypeName, ty types.Type, pos token.Pos) (out []ast.Expr) {
	qual := func(p *types.Package) string {
		if p == tn.Pkg() {
			return ""
		}
		return p.Name()
	}
	st := ty.Underlying().(*types.Struct)
	for _, i := range u.holders[tn] {
		f := st.Field(i)
		// The type check finds a name that is another type here.
		e, err := parser.ParseExpr("&" + types.TypeString(f.Type(), qual) + "{}")
		if err != nil {
			u.fail(tn, pos, "a literal with the type "+f.Type().String())
			return nil
		}
		ast.Inspect(e, func(n ast.Node) bool {
			if n != nil {
				setPos(n, pos)
			}
			return true
		})
		out = append(out, &ast.KeyValueExpr{Key: &ast.Ident{NamePos: pos, Name: f.Name()}, Colon: pos, Value: e})
	}
	return out
}

// setPos gives each position in the node n itself the value pos.
func setPos(n ast.Node, pos token.Pos) {
	v := reflect.ValueOf(n).Elem()
	for i := range v.NumField() {
		if f := v.Field(i); f.Type() == reflect.TypeFor[token.Pos]() {
			f.SetInt(int64(pos))
		}
	}
}

// typeArg looks at a type argument: a generic function can make a value of it. The
// declaration of a type in it has its own rule.
func (u *innerUses) typeArg(ty types.Type, at token.Pos) {
	if tn := u.holder(ty); tn != nil {
		u.fail(tn, at, "the type argument "+tn.Name())
		return
	}
	switch ty := types.Unalias(ty).(type) {
	case *types.Named:
		for a := range ty.TypeArgs().Types() {
			u.typeArg(a, at)
		}
	case *types.Pointer:
		if u.holder(ty.Elem()) == nil {
			u.typeArg(ty.Elem(), at)
		}
	case interface{ Elem() types.Type }: // a slice, an array, a map or a channel
		if m, ok := ty.(*types.Map); ok {
			u.typeArg(m.Key(), at)
		}
		u.typeArg(ty.Elem(), at)
	case *types.Struct:
		for f := range ty.Fields() {
			u.typeArg(f.Type(), at)
		}
	}
}

// innerPointers has the fields that became a pointer, as heapMarked has the types.
var innerPointers sync.Map

// IsInnerNode tells if the field f is a node in a node in the source of the program, and a
// pointer in the model.
func IsInnerNode(f *types.Var) bool {
	_, ok := innerPointers.Load(f.Origin())
	return ok
}

// mark records the fields of the type tn of the new package that became a pointer.
func (in *innerNodes) mark(tn *types.TypeName) {
	st, ok := tn.Type().Underlying().(*types.Struct)
	if in == nil || !ok {
		return
	}
	for old := range in.owner {
		for f := range st.Fields() {
			if f.Pos() == old.Pos() {
				innerPointers.Store(f, true)
			}
		}
	}
}

// contract makes the change in the contract expression e, whose names are those at pos, and
// gives the new expression. The error is the reason that go2lean cannot read e.
func (in *innerNodes) contract(fset *token.FileSet, e ast.Expr, pos token.Pos) (ast.Expr, error) {
	if in == nil || len(in.owner) == 0 {
		return e, nil
	}
	info := &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Uses: map[*ast.Ident]types.Object{}, Selections: map[*ast.SelectorExpr]*types.Selection{}}
	if err := types.CheckExpr(fset, in.pkg, pos, e, info); err != nil {
		if te, ok := err.(types.Error); ok {
			err = errors.New(te.Msg)
		}
		return e, err
	}
	var why error
	u := &innerUses{info: info, owner: in.owner, holders: in.holders}
	u.fail = func(tn *types.TypeName, _ token.Pos, what string) {
		if why == nil {
			why = errors.New(what + ", which a contract cannot have")
		}
	}
	top := &ast.ParenExpr{X: e}
	u.scan(top)
	if why != nil {
		return e, why
	}
	for _, x := range u.edits {
		x.put()
	}
	return top.X, nil
}

// uses tells if an expression of the new package, with the types of info, has a field that
// became a pointer.
func (in *innerNodes) uses(info *types.Info) bool {
	if in != nil {
		for _, s := range info.Selections {
			f, ok := s.Obj().(*types.Var)
			for old := range in.owner {
				if ok && f.Pos() == old.Pos() {
					return true
				}
			}
		}
	}
	return false
}
