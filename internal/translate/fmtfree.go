package translate

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"slices"
)

// Format methods, for a print whose text the model does not know (issue #1630).
//
// fmt.Sprintf(format, args...) gives a text that is new for each call
// (Std.fmtSprintfArgs). So it does not matter what a Format method prints, but
// only that it ends, and that it changes nothing but the text. This file has the
// rule for that. It is the rule for a String or Error method (fmtpure.go) with
// these changes, which are on while freeFormat is:
//
//   - A Format(fmt.State, rune) method of the package can be pure. Each call
//     whose text the model computes still refuses one, as its text is then not
//     that of the String or Error method.
//   - The method can use its fmt.State, and hand it to a function of the package
//     with a parameter of that type: fmtStateUses has the list. Any other use is not
//     pure. fmt keeps the state after the call, and its memory is used again, so
//     no code may keep it. The state is the one of fmt: the rule starts at a
//     print, and each call gives a state that it got.
//   - The purity is decided for each verb. A method of this kind calls itself
//     with another verb, f.Format(s, 's') for a 'v', and prints an error inside it
//     with the verb that it has. So a switch on the verb counts with the cases of
//     the verb alone.
//   - It can read the tables of the run time for an address (freeStdFuncs).
//
// A Format method that the code calls itself is not seen here: fmt.State has no
// model, so a method with one is not in the model either.

// purityKey is a function with the verb that it gets, if it has a fmt.State.
type purityKey struct {
	fn   *types.Func
	verb int64 // a rune, or one of the below; 0 for a function with no state
}

const (
	// verbAny is a verb that is not known.
	verbAny int64 = math.MaxInt64 - iota
	// verbOther is one that no switch of the function has a case for.
	verbOther
)

// fmtFrame is the function whose body is being decided.
type fmtFrame struct {
	// states are its parameters of the type fmt.State.
	states map[types.Object]bool
	// verbVar is its one parameter of the type rune, if the body does not assign
	// it, and verb the value.
	verbVar types.Object
	verb    int64
}

// freeFormat turns the rule of this file on, until the function that it gives runs.
func (t *translator) freeFormat() func() {
	pure, stack, shrink, free, verb, frame := t.fmtPure, t.fmtStack, t.fmtShrink, t.fmtFree, t.fmtVerb, t.fmtFrame
	t.fmtPure, t.fmtStack, t.fmtShrink, t.fmtFree, t.fmtVerb, t.fmtFrame = t.fmtFreePure, nil, false, true, verbAny, nil
	if t.fmtPure == nil {
		t.fmtPure = map[purityKey]*purity{}
		t.fmtFreePure = t.fmtPure
	}
	return func() {
		t.fmtPure, t.fmtStack, t.fmtShrink, t.fmtFree, t.fmtVerb, t.fmtFrame = pure, stack, shrink, free, verb, frame
	}
}

// printsAnyText recognizes the two slice prints whose text the model
// does not know.
func (t *translator) printsAnyText(c *ast.CallExpr) bool {
	return c.Ellipsis.IsValid() && (len(c.Args) == 2 && isPkgFunc(t.info, c, "fmt", "Sprintf") ||
		len(c.Args) == 1 && isPkgFunc(t.info, c, "fmt", "Sprintln"))
}

// isFmtState tells if ty is fmt.State.
func isFmtState(ty types.Type) bool {
	n, ok := types.Unalias(ty).(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "fmt" && n.Obj().Name() == "State"
}

// hasState tells if fn has a parameter of the type fmt.State.
func hasState(fn *types.Func) bool {
	for p := range fn.Signature().Params().Variables() {
		if isFmtState(p.Type()) {
			return true
		}
	}
	return false
}

// verbParam gives the index of the one parameter of fn of the type rune, or -1.
func verbParam(fn *types.Func) int {
	at := -1
	for i := range fn.Signature().Params().Len() {
		if b, ok := types.Unalias(fn.Signature().Params().At(i).Type()).(*types.Basic); ok && b.Kind() == types.Int32 {
			if at >= 0 {
				return -1
			}
			at = i
		}
	}
	return at
}

// verbVarOf gives the parameter of verbParam of fn, or nil if there is none, if it
// has no name, or if the body assigns it.
func (t *translator) verbVarOf(fn *types.Func) types.Object {
	i, fd := verbParam(fn), t.declOf(fn)
	if i < 0 || fd == nil || fd.Body == nil {
		return nil
	}
	v := fn.Signature().Params().At(i)
	if v.Name() == "" || v.Name() == "_" || t.assignsVar(fd.Body, v) {
		return nil
	}
	return v
}

// stateImpurity is impurity for fn, a function of the package that has a
// fmt.State, with the verb.
func (t *translator) stateImpurity(fn *types.Func, verb int64) string {
	fn = fn.Origin()
	v := t.verbVarOf(fn)
	if v == nil {
		return t.impurityAt(purityKey{fn: fn})
	}
	if verb != verbAny {
		return t.impurityAt(purityKey{fn, verb})
	}
	verbs := []int64{verbOther}
	ast.Inspect(t.declOf(fn).Body, func(n ast.Node) bool {
		if s, ok := n.(*ast.SwitchStmt); ok && t.switchesOn(s, v) {
			for _, c := range s.Body.List {
				for _, e := range c.(*ast.CaseClause).List {
					if r, ok := t.runeConst(e); ok {
						verbs = append(verbs, r)
					}
				}
			}
		}
		return true
	})
	for _, r := range verbs {
		if why := t.impurityAt(purityKey{fn, r}); why != "" {
			return why
		}
	}
	return ""
}

// runeConst gives the value of e, a constant.
func (t *translator) runeConst(e ast.Expr) (int64, bool) {
	v := t.info.Types[e].Value
	if v == nil {
		return 0, false
	}
	return constant.Int64Val(constant.ToInt(v))
}

// switchesOn tells if s is a switch on the variable v with constant cases.
func (t *translator) switchesOn(s *ast.SwitchStmt, v types.Object) bool {
	id, ok := ast.Unparen(s.Tag).(*ast.Ident)
	if s.Tag == nil || !ok || v == nil || t.info.Uses[id] != v {
		return false
	}
	for _, c := range s.Body.List {
		for _, e := range c.(*ast.CaseClause).List {
			if _, ok := t.runeConst(e); !ok {
				return false
			}
		}
	}
	return true
}

// verbClauses gives the clauses of s that run for the verb of the function that is
// being decided, or ok false if s is not a switch on that verb, or the verb is not
// known.
func (t *translator) verbClauses(s *ast.SwitchStmt) (run []*ast.CaseClause, ok bool) {
	f := t.fmtFrame
	if f == nil || f.verb == verbAny || !t.switchesOn(s, f.verbVar) {
		return nil, false
	}
	at := -1
	for i, c := range s.Body.List {
		c := c.(*ast.CaseClause)
		if c.List == nil && at < 0 {
			at = i // the default clause, if no case has the verb
		}
		for _, e := range c.List {
			if r, _ := t.runeConst(e); r == f.verb {
				at = i
			}
		}
		if at == i && c.List != nil {
			break
		}
	}
	for ; at >= 0; at++ {
		c := s.Body.List[at].(*ast.CaseClause)
		run = append(run, c)
		if len(c.Body) == 0 {
			break
		}
		if b, ok := c.Body[len(c.Body)-1].(*ast.BranchStmt); !ok || b.Tok != token.FALLTHROUGH {
			break
		}
	}
	return run, true
}

// argVerb gives the verb that e, an argument for a parameter of the type rune, is.
func (t *translator) argVerb(e ast.Expr) int64 {
	if r, ok := t.runeConst(e); ok {
		return r
	}
	if id, ok := ast.Unparen(e).(*ast.Ident); ok && t.fmtFrame != nil && t.fmtFrame.verbVar != nil && t.info.Uses[id] == t.fmtFrame.verbVar {
		if t.fmtFrame.verb == verbOther {
			return verbAny // the callee can have a case for it
		}
		return t.fmtFrame.verb
	}
	return verbAny
}

// printVerb gives the verb with which c, a call of the function fn of fmt, prints
// its argument a.
func (t *translator) printVerb(c *ast.CallExpr, fn *types.Func, a ast.Expr) int64 {
	if c.Ellipsis.IsValid() {
		return verbAny
	}
	if fn.Name()[len(fn.Name())-1] != 'f' {
		return 'v'
	}
	v, ok := t.verbOfArg(c, fn, a)
	if !ok || v.verb == 'w' {
		return verbAny
	}
	return int64(v.verb)
}

// isState tells if e is a fmt.State that the function that is being decided got.
func (t *translator) isState(e ast.Expr) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	return ok && t.fmtFrame != nil && t.fmtFrame.states[t.info.Uses[id]]
}

// fmtStateUses gives the names in body that use a fmt.State in an accepted way: a call
// of a method of it, the writer of a print or of io.WriteString, and an argument
// for the fmt.State of a function of the package.
func (t *translator) fmtStateUses(body ast.Node) map[*ast.Ident]bool {
	out := map[*ast.Ident]bool{}
	accept := func(e ast.Expr) {
		if t.isState(e) {
			out[ast.Unparen(e).(*ast.Ident)] = true
		}
	}
	ast.Inspect(body, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
			accept(sel.X)
		}
		fn := t.callee(c)
		if fn == nil || fn.Pkg() == nil {
			return true
		}
		switch {
		case fn.Pkg() == t.pkg:
			for i := range c.Args {
				if ps := fn.Signature().Params(); i < ps.Len() && isFmtState(ps.At(i).Type()) {
					accept(c.Args[i])
				}
			}
		case t.printsToState(c, fn):
			accept(c.Args[0])
		}
		return true
	})
	return out
}

// printsToState tells if c, a call of fn, writes a text to a fmt.State.
func (t *translator) printsToState(c *ast.CallExpr, fn *types.Func) bool {
	if len(c.Args) == 0 || !t.isState(c.Args[0]) {
		return false
	}
	switch fn.FullName() {
	case "io.WriteString", "fmt.Fprint", "fmt.Fprintf", "fmt.Fprintln":
		return true
	}
	return false
}

// freeStdFuncs are functions of the standard library that a Format method can call
// too: they only read their arguments and tables that do not change, and end.
var freeStdFuncs = map[string]bool{
	"path.Base": true, "path/filepath.Base": true, "runtime.FuncForPC": true,
}

// runtimeFunc tells if e is a *runtime.Func that runtime.FuncForPC gave: the call,
// or a local variable that has nothing else. A method of another one can read
// memory that is not of a function.
func (t *translator) runtimeFunc(body ast.Node, e ast.Expr) bool {
	fromPC := func(e ast.Expr) bool {
		c, ok := ast.Unparen(e).(*ast.CallExpr)
		return ok && isPkgFunc(t.info, c, "runtime", "FuncForPC")
	}
	if fromPC(e) {
		return true
	}
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok || t.info.Uses[id] == nil || t.assignsVar(body, t.info.Uses[id]) {
		return false
	}
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		if a, ok := n.(*ast.AssignStmt); ok && a.Tok == token.DEFINE && len(a.Lhs) == 1 && len(a.Rhs) == 1 {
			if x, ok := a.Lhs[0].(*ast.Ident); ok && t.info.Defs[x] == t.info.Uses[id] && fromPC(a.Rhs[0]) {
				found = true
			}
		}
		return !found
	})
	return found
}

// freeCall tells if the rule of this file accepts c, a call of fn of the standard
// library, whose arguments the rule for a pure method still checks. prints tells
// that fmt prints the arguments of c.
func (t *translator) freeCall(c *ast.CallExpr, fn *types.Func) (ok, prints bool) {
	if !t.fmtFree || fn.Pkg() == nil {
		return false, false
	}
	if t.printsToState(c, fn) {
		return true, fn.Pkg().Path() == "fmt"
	}
	sel, isSel := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	switch {
	case fn.Signature().Recv() == nil:
		return freeStdFuncs[fn.Pkg().Path()+"."+fn.Name()], false
	case !isSel:
		return false, false
	case t.isState(sel.X):
		return slices.Contains([]string{"Write", "Width", "Precision", "Flag"}, fn.Name()), false
	case slices.Contains([]string{"(*runtime.Func).Name", "(*runtime.Func).FileLine", "(*runtime.Func).Entry"}, fn.FullName()):
		return len(t.fmtStack) > 0 && t.runtimeFunc(t.declOf(t.fmtStack[len(t.fmtStack)-1].fn).Body, sel.X), false
	}
	return false, false
}

// givesErrorField gives the field of c, a call x.M() of a method of the package
// whose body is only return r.f with r its receiver: x.f. Else ok is false.
func (t *translator) givesErrorField(e ast.Expr) (x ast.Expr, field *types.Selection, ok bool) {
	c, isCall := ast.Unparen(e).(*ast.CallExpr)
	if !isCall || len(c.Args) != 0 {
		return nil, nil, false
	}
	sel, isSel := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !isSel {
		return nil, nil, false
	}
	s := t.info.Selections[sel]
	fn := t.callee(c)
	if s == nil || s.Kind() != types.MethodVal || len(s.Index()) != 1 || fn == nil || fn.Pkg() != t.pkg {
		return nil, nil, false
	}
	fd := t.declOf(fn)
	if fd == nil || fd.Body == nil || len(fd.Body.List) != 1 {
		return nil, nil, false
	}
	r, isReturn := fd.Body.List[0].(*ast.ReturnStmt)
	if !isReturn || len(r.Results) != 1 {
		return nil, nil, false
	}
	f, isSel := ast.Unparen(r.Results[0]).(*ast.SelectorExpr)
	if !isSel {
		return nil, nil, false
	}
	id, isID := ast.Unparen(f.X).(*ast.Ident)
	if recv := t.recvVar(fn); !isID || recv == nil || t.info.Uses[id] != recv {
		return nil, nil, false
	}
	return sel.X, t.info.Selections[f], t.info.Selections[f] != nil
}
