package translate

// A reflect.Value that can write (issue #1910).
//
// A package that gives a parameter of type any to reflect.ValueOf, and calls SetString of a
// reflect.Value, gets another model of reflect than the one of reflect.go, which only reads:
// Go2Lean.ReflectTree (lean/Go2Lean/ReflectTree.lean). The value that the caller gives as an any is
// a tree in the state Mem of the package, and a reflect.Value is a place in it. So two Values of one
// place see the same writes, as in Go.
//
//	func Fill(spec any, text string) { v := reflect.ValueOf(spec).Elem(); … }
//
// In the model the parameter spec is the Value that reflect.ValueOf(spec) gives.
// The rules, each to keep the model the same as Go:
//
//   - A parameter of type any is only the argument of reflect.ValueOf, or of a
//     function of the package. There is no other value of type any (treeAny).
//   - A reflect.Value is only a local, a parameter or a result of a function that is
//     not exported, and the receiver of one of reflectTreeMethods (treeValue). It is never
//     in an interface, a struct or a function literal, and never compared.
//   - The tree is all of the memory that the package has: it has no variable that
//     changes, no //lean:heap type, no trusted function, and a function with an any
//     has no other parameter with memory in it. It has and uses no exported variable, as
//     the caller can give a pointer to one, and calls no other package of the program.
//     Then no write of the tree can change anything else, and no other write can change
//     the tree (checkTree).
//   - The contract of a function with an any assumes that the argument is a tree
//     (ReflectTree.Arg, docs/trust.md).

import (
	"fmt"
	"go/ast"
	"go/types"
	"slices"
	"strings"
)

// treeValueType is the Lean type of a reflect.Value in such a package.
const treeValueType = "Go2Lean.ReflectTree.Value"

// A reflectTreeMethod is the Lean term of a method of a reflect.Value: %s is the Value.
type reflectTreeMethod struct {
	lean string
	// state tells that it reads or writes the tree, write that it writes.
	state, write bool
}

// reflectTreeMethods are the methods that the model has. Each other one is an error, and not
// a guess: spike/reflect compares each one of these with Go.
var reflectTreeMethods = map[string]reflectTreeMethod{
	"IsValid":   {lean: "pure (%s).IsValid"},
	"Kind":      {lean: "pure (%s).goKind"},
	"CanSet":    {lean: "pure (%s).CanSet"},
	"CanAddr":   {lean: "pure (%s).CanAddr"},
	"NumField":  {lean: "(%s).goNumField"},
	"Field":     {lean: "(%s).goField"},
	"Elem":      {lean: "(%s).Elem", state: true},
	"SetString": {lean: "(%s).SetString", state: true, write: true},
}

// reflectValueMethod gives the method if c is a call v.M(…) of a method of reflect.Value,
// and the selector.
func (t *translator) reflectValueMethod(c *ast.CallExpr) (*types.Func, *ast.SelectorExpr) {
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return nil, nil
	}
	s := t.info.Selections[sel]
	if s == nil || s.Kind() != types.MethodVal || len(s.Index()) != 1 || !isReflectValue(s.Recv()) {
		return nil, nil
	}
	fn, _ := s.Obj().(*types.Func)
	return fn, sel
}

func isReflectValue(ty types.Type) bool { return reflectNamed(ty) == "Value" }

// findTree finds out if the package has the model of this file: a function gives its parameter of
// type any to reflect.ValueOf, and a function calls a method of a reflect.Value that the model has
// and that writes. A function that nothing with a contract uses does not count: go2lean leaves it
// out if it does not translate, and it must not take the model of the other functions away.
func (t *translator) findTree(funcs []*ast.FuncDecl) {
	t.treeAt = nil
	takes := false
	for _, fd := range funcs {
		if fd.Body == nil || docHas(fd.Doc, "//lean:trusted") || t.scope.skippable(t.funcObj(fd)) {
			continue
		}
		ps := allParams(t.funcObj(fd).Signature())
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			c, ok := n.(*ast.CallExpr)
			if !ok {
				return true
			}
			if isPkgFunc(t.info, c, "reflect", "ValueOf") && len(c.Args) == 1 {
				if id, ok := ast.Unparen(c.Args[0]).(*ast.Ident); ok && isAny(t.typeOf(id)) {
					v, _ := t.info.Uses[id].(*types.Var)
					takes = takes || slices.Contains(ps, v)
				}
			}
			if fn, _ := t.reflectValueMethod(c); fn != nil && t.treeAt == nil && reflectTreeMethods[fn.Name()].write {
				t.treeAt, t.treeIn = c, strings.TrimPrefix(funcKey(t.funcObj(fd)), t.pkg.Path()+".")
			}
			return true
		})
	}
	if !takes {
		t.treeAt = nil
	}
}

// tree tells if the package has the model of this file.
func (t *translator) tree() bool { return t.treeAt != nil }

// treeStep tells if c reads the tree, and if it writes it.
func (t *translator) treeStep(c *ast.CallExpr) (state, write bool) {
	if !t.tree() {
		return false, false
	}
	fn, _ := t.reflectValueMethod(c)
	if fn == nil {
		return false, false
	}
	m := reflectTreeMethods[fn.Name()]
	return m.state, m.write
}

// treeQuiet tells if c is a call of reflect that the model has: it runs no code of the
// caller, as it calls no method of a value.
func (t *translator) treeQuiet(c *ast.CallExpr) bool {
	if !t.tree() {
		return false
	}
	if isPkgFunc(t.info, c, "reflect", "ValueOf") {
		return true
	}
	fn, _ := t.reflectValueMethod(c)
	if fn == nil {
		return false
	}
	_, ok := reflectTreeMethods[fn.Name()]
	return ok
}

// treeCall translates a call of reflect in such a package to a term of GoM or HeapM.
func (f *funcCtx) treeCall(c *ast.CallExpr) string {
	t := f.t
	fn := t.callee(c)
	if fn.FullName() == "reflect.ValueOf" && len(c.Args) == 1 {
		if id, ok := ast.Unparen(c.Args[0]).(*ast.Ident); ok && t.treeParam(id) {
			return "pure " + atom(f.value(id))
		}
		return t.treeNo(c, "reflect.ValueOf of a value that is not a parameter of type any")
	}
	m, sel := t.reflectValueMethod(c)
	if m == nil {
		return t.treeNo(c, fn.FullName())
	}
	tm, ok := reflectTreeMethods[m.Name()]
	if !ok {
		return t.treeNo(c, "the method "+m.Name()+" of a reflect.Value")
	}
	return fmt.Sprintf(tm.lean, f.value(sel.X)) + f.callArgs(c, m.Signature(), nil)
}

// treeNo is the error for something of reflect that the model of this file does not have.
func (t *translator) treeNo(at ast.Node, what string) string {
	return t.unsupportedIn(at, what+" in a package that writes through a reflect.Value (in "+t.treeIn+", "+t.shortPos(t.treeAt.Pos())+"): the model of such a package has reflect.ValueOf of a parameter of type any, and of a Value IsValid, Kind, CanSet, CanAddr, Elem, NumField, Field and SetString", issueTree)
}

const issueTree = 1910

// treeParam tells if id is a parameter of type any.
func (t *translator) treeParam(id *ast.Ident) bool {
	v, ok := t.info.Uses[id].(*types.Var)
	return ok && isAny(v.Type()) && t.treeParams[v]
}

// checkTree checks the rules at the top of this file, for the functions in the model.
func (t *translator) checkTree(funcs []*ast.FuncDecl, imported bool) {
	if !t.tree() {
		return
	}
	no := func(at ast.Node, why string) {
		t.unsupportedIn(at, why+", in a package that writes the value of its caller through a reflect.Value (in "+t.treeIn+", "+t.shortPos(t.treeAt.Pos())+"): the model has that value as a tree, which nothing else can reach", issueTree)
	}
	// A function with an error and no contract is not in the model. So each function with the value
	// of the caller gets the error, and not only the first one.
	why := ""
	switch {
	case len(t.stateOrder) > 0:
		why = "the package-level variable " + t.stateOrder[0].Name() + ", which a function changes"
	case len(t.markedTypes()) > 0:
		why = "the //lean:heap type " + t.markedTypes()[0].Name()
	case t.docsHave("//lean:system"):
		why = "a concurrent program"
	case imported:
		why = "a call from another package, which gives an argument of its own type"
	}
	for _, n := range t.pkg.Scope().Names() {
		if v, ok := t.pkg.Scope().Lookup(n).(*types.Var); ok && why == "" && t.treeVar(v) {
			why = "the exported variable " + n + ", which the caller can give a pointer to"
		}
	}
	for _, fd := range funcs {
		if why != "" && (t.heapFuncs[t.funcObj(fd)] || t.takesTree(t.funcObj(fd))) {
			no(fd, why)
		}
	}
	t.treeParams = map[*types.Var]bool{}
	for _, fd := range funcs {
		if docHas(fd.Doc, "//lean:trusted") {
			no(fd, "a //lean:trusted function")
			continue
		}
		var tree *types.Var
		ps := allParams(t.funcObj(fd).Signature())
		for _, p := range ps {
			if isAny(p.Type()) {
				if tree != nil {
					no(fd, "two parameters of type any")
				}
				tree = p
				t.treeParams[p] = true
			}
		}
		for _, p := range ps {
			if tree != nil && p != tree && !treeFlat(p.Type()) {
				no(fd, "the parameter "+p.Name()+" of type "+types.TypeString(p.Type(), t.qualifier)+", which can have the memory that "+tree.Name()+" has")
			}
		}
	}
	for _, fd := range funcs {
		if fd.Body != nil {
			t.checkTreeUses(fd, no)
		}
	}
}

// treeFlat tells if a value of type ty has no memory that another value can share. A
// reflect.Value is a place in the tree.
func treeFlat(ty types.Type) bool {
	if isReflectValue(ty) {
		return true
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return u.Kind() != types.UnsafePointer
	case *types.Array:
		return treeFlat(u.Elem())
	case *types.Struct:
		for i := range u.NumFields() {
			if !treeFlat(u.Field(i).Type()) {
				return false
			}
		}
		return true
	}
	return false
}

// checkTreeUses checks each use of a value of type any and of a reflect.Value in fd.
func (t *translator) checkTreeUses(fd *ast.FuncDecl, no func(ast.Node, string)) {
	var stack []ast.Node
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		e, ok := n.(ast.Expr)
		if !ok {
			switch n := n.(type) {
			case *ast.GoStmt:
				no(n, "a go statement")
			case *ast.DeferStmt:
				no(n, "a defer statement")
			}
			return true
		}
		if _, ok := e.(*ast.FuncLit); ok {
			no(e, "a function literal")
			return true
		}
		if c, ok := e.(*ast.CallExpr); ok {
			t.checkTreeArgs(c, no)
			if fn := t.callee(c); fn != nil && fn.Pkg() != t.pkg && !t.isStd(fn) {
				no(e, "a call of "+fn.FullName()+", which can read a variable that the caller gives a pointer to")
			}
		}
		if id, ok := e.(*ast.Ident); ok {
			if v, ok := t.info.Uses[id].(*types.Var); ok && t.treeVar(v) {
				no(e, "the exported variable "+v.Name()+", which the caller can give a pointer to")
			}
		}
		tv := t.info.Types[e]
		ty := tv.Type
		if id, ok := e.(*ast.Ident); ok && ty == nil {
			if o := t.info.ObjectOf(id); o != nil {
				ty = o.Type()
			}
		}
		if ty == nil || tv.IsType() {
			return true
		}
		if _, ok := e.(*ast.ParenExpr); ok {
			return true // what is in it
		}
		i := len(stack) - 2
		for i > 0 {
			if _, ok := stack[i].(*ast.ParenExpr); !ok {
				break
			}
			i--
		}
		switch {
		case isAny(ty):
			if !t.treeAny(e, stack[i]) {
				no(e, "a value of type any that is not the argument of reflect.ValueOf or of a function of the package")
			}
		case isReflectValue(ty):
			if !t.treeValue(e, stack[i]) {
				no(e, "a reflect.Value that is not a local, an argument or a result of a function of the package, or the receiver of a method")
			}
		case holdsReflect(ty, map[types.Type]bool{}):
			if _, ok := ty.(*types.Signature); !ok && reflectNamed(ty) != "Kind" {
				if tup, ok := ty.(*types.Tuple); !ok || tup.Len() > 0 {
					no(e, "a value of type "+types.TypeString(ty, t.qualifier))
				}
			}
		}
		return true
	})
}

// treeVar tells if v is a package-level variable that the caller can have a pointer to: an exported
// one. Nothing can write an error of errors.New or io.EOF, and the methods in reflectTreeMethods
// write no variable of an interface type.
func (t *translator) treeVar(v *types.Var) bool {
	return isGlobalVar(v) && v.Exported() && !(isError(v.Type()) && (t.sentinels[v] || stdSentinelKey(v) != ""))
}

// checkTreeArgs rejects an argument that becomes an any at the call c: the value of an any is the
// value of the caller. fmt and the like take one too, and print it.
func (t *translator) checkTreeArgs(c *ast.CallExpr, no func(ast.Node, string)) {
	fn := t.callee(c)
	if fn == nil || fn.Pkg() != t.pkg {
		return
	}
	ps := fn.Signature().Params()
	for i, a := range c.Args {
		if i < ps.Len() && isAny(ps.At(i).Type()) && !isAny(t.typeOf(a)) {
			no(a, "an argument of type "+types.TypeString(t.typeOf(a), t.qualifier)+" for the parameter "+ps.At(i).Name()+" of type any")
		}
	}
}

// ownCallArg tells if e is an argument of the call c of a function of the package, and its
// parameter has the type of e.
func (t *translator) ownCallArg(e ast.Expr, parent ast.Node) bool {
	c, ok := parent.(*ast.CallExpr)
	if !ok || c.Ellipsis.IsValid() {
		return false
	}
	fn := t.callee(c)
	if fn == nil || fn.Pkg() != t.pkg || fn.Signature().Variadic() || fn.Signature().TypeParams().Len() > 0 {
		return false
	}
	for i, a := range c.Args {
		if ast.Unparen(a) == ast.Unparen(e) {
			return i < fn.Signature().Params().Len() && types.Identical(fn.Signature().Params().At(i).Type(), t.typeOf(e))
		}
	}
	return false
}

// treeAny tells if the use of e, of type any, is one that the model has.
func (t *translator) treeAny(e ast.Expr, parent ast.Node) bool {
	id, ok := e.(*ast.Ident)
	if !ok || !t.treeParam(id) {
		return false
	}
	if c, ok := parent.(*ast.CallExpr); ok && len(c.Args) == 1 && isPkgFunc(t.info, c, "reflect", "ValueOf") {
		return true
	}
	return t.ownCallArg(e, parent)
}

// treeValue tells if the use of e, a reflect.Value, is one that the model has.
func (t *translator) treeValue(e ast.Expr, parent ast.Node) bool {
	switch e.(type) {
	case *ast.Ident, *ast.CallExpr:
	default:
		return false
	}
	switch p := parent.(type) {
	case *ast.SelectorExpr:
		s := t.info.Selections[p]
		return s != nil && s.Kind() == types.MethodVal
	case *ast.AssignStmt:
		return len(p.Lhs) == len(p.Rhs)
	case *ast.ExprStmt:
		return true
	case *ast.ReturnStmt:
		return true
	case *ast.ValueSpec:
		return len(p.Names) == len(p.Values)
	}
	return t.ownCallArg(e, parent)
}

// treeArgs gives what the contract of fd assumes of its parameters of type any, in the state h.
func (t *translator) treeArgs(f *funcCtx, h string) []string {
	var out []string
	for _, p := range allParams(f.sig) {
		if t.tree() && t.treeParams[p] {
			out = append(out, fmt.Sprintf("Go2Lean.ReflectTree.Arg %s %s.reflect", f.paramNames[p], h))
		}
	}
	return out
}

// takesTree tells if fn has a parameter that is a value of the caller or a place in it.
func (t *translator) takesTree(fn *types.Func) bool {
	return t.tree() && slices.ContainsFunc(allParams(fn.Signature()), func(p *types.Var) bool {
		return isAny(p.Type()) || isReflectValue(p.Type())
	})
}

// anyNil is the Lean term of a nil any.
func (t *translator) anyNil() string {
	if t.tree() {
		return "none"
	}
	return "GoAny.nil"
}
