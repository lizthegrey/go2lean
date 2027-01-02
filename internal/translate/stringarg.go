package translate

import (
	"go/ast"
	"go/constant"
	"go/types"
	"strings"
)

// A stringArg is an argument of fmt.Errorf or fmt.Sprintf that writeStringArgs made a call of
// its String method.
type stringArg struct {
	arg ast.Expr
	ty  types.Type
	fn  *types.Func
}

// writeStringArgs writes the call of String that fmt makes for an argument of a type of the
// package, before the analyses: fmt.Errorf("%s", s.state) is fmt.Errorf("%s", s.state.String()).
// So the method is in the model, and the proofs know the text.
//
// The verb is %s, %v or %q with no #: for these fmt formats the string as it does for an
// argument that is a string. In Sprint the two differ, as a string gets no space around it. A
// pointer receiver does not count, as fmt gets a copy of the value. Nor does a type that can reach
// memory: fmt calls String after it has all arguments, and one of them can write that memory.
// checkStringArgs does the rest. A concurrent program has its own rules for these arguments.
func (t *translator) writeStringArgs() {
	if t.docsHave("//lean:system") {
		return
	}
	for _, f := range t.files {
		ast.Inspect(f, func(n ast.Node) bool {
			c, ok := n.(*ast.CallExpr)
			if !ok || c.Ellipsis.IsValid() || !isPkgFunc(t.info, c, "fmt", "Errorf") && !isPkgFunc(t.info, c, "fmt", "Sprintf") {
				return true
			}
			v := t.info.Types[c.Args[0]].Value
			if v == nil || v.Kind() != constant.String {
				return true
			}
			verbs, ok := fmtVerbs(constant.StringVal(v))
			if !ok || len(verbs) != len(c.Args)-1 {
				return true
			}
			for i, a := range c.Args[1:] {
				if !strings.ContainsRune("svq", rune(verbs[i].verb)) || strings.Contains(verbs[i].flags, "#") {
					continue
				}
				switch a.(type) {
				case *ast.Ident, *ast.SelectorExpr, *ast.IndexExpr, *ast.CallExpr, *ast.ParenExpr:
				default:
					continue
				}
				named, ok := types.Unalias(t.info.TypeOf(a)).(*types.Named)
				if !ok || types.IsInterface(named) || named.TypeArgs().Len() > 0 || reachesData(named) {
					continue
				}
				ms := t.fmtMethods(named)
				if len(ms) != 1 || len(ms[0].Index()) != 1 {
					continue // Error comes before String
				}
				fn := ms[0].Obj().(*types.Func)
				if fn.Name() != "String" || fn.Pkg() != t.pkg || !isGoStringMethod(fn) {
					continue
				}
				id := &ast.Ident{NamePos: a.Pos(), Name: fn.Name()}
				sel := &ast.SelectorExpr{X: a, Sel: id}
				call := &ast.CallExpr{Fun: sel, Lparen: a.Pos(), Rparen: a.End() - 1}
				t.info.Uses[id] = fn
				t.info.Selections[sel] = ms[0]
				tv := t.info.Types[c] // c is a value too
				tv.Type = ms[0].Type()
				t.info.Types[sel] = tv
				tv.Type = types.Typ[types.String]
				t.info.Types[call] = tv
				c.Args[i+1] = call
				t.stringArgs = append(t.stringArgs, stringArg{a, named, fn})
			}
			return true
		})
	}
}

// checkStringArgs rejects the calls of writeStringArgs whose method is not pure, or can panic:
// fmt recovers a panic of String and prints it, and the model would stop.
func (t *translator) checkStringArgs() {
	for _, s := range t.stringArgs {
		why := ""
		if t.fmtHook(s.ty) != "" {
			why = "it is not pure: " + t.fmtWhy
		} else if p := t.methodPanic(s.fn); p != "" {
			why = "it can panic, and fmt recovers that, but the model does not: " + p
		}
		if why == "" {
			continue
		}
		ty := types.TypeString(s.ty, t.qualifier)
		t.unsupportedFix(s.arg, "an argument of fmt of a type with a String method that is not pure or can panic",
			"an argument of fmt of type "+ty+", which fmt prints with its String method: "+why,
			"Make the method pure, with nothing in it that can panic, or call it yourself and print the result.")
	}
}
