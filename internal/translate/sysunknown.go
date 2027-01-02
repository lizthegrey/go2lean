package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
)

// Text that a concurrent program builds, as fmt.Sprintf and s + t.
//
// The model has a number for each string constant, and no other operation on a
// string than ==. A text that the program builds is one value, unknownText: a
// list with one element. A string constant, nil and the errors of context are
// integers, so no one of them is this value.
//
// A comparison looks for the unknown value in the model. If one side is it, the
// model takes each of the two answers (sf.choice): a proof is true for each text
// that Go can have there. The model can then have runs that Go does not have, so
// a search can give a false alarm, and never a false proof. What compares text
// with one answer is an error in a program that builds text: see textCheck, and
// the comparisons in //lean:always (stateExpr).
const unknownText = "(.snoc .nil (.lit 0))"

// sysTextFuncs are the library functions that give a text or an error that the
// model does not know, or a boolean about a text. They change nothing, do not
// wait and do not panic. "print" writes its arguments to the standard output,
// and is a statement.
var sysTextFuncs = map[string]string{
	"fmt.Sprintf": "text", "fmt.Sprint": "text", "fmt.Sprintln": "text",
	"fmt.Errorf": "text", "errors.New": "text",
	"fmt.Printf": "print", "fmt.Print": "print", "fmt.Println": "print",
	"log.Printf": "print", "log.Print": "print", "log.Println": "print",
	"strings.Join": "text", "strings.Replace": "text", "strings.ReplaceAll": "text",
	"strings.ToLower": "text", "strings.ToUpper": "text",
	"strings.Trim": "text", "strings.TrimLeft": "text", "strings.TrimRight": "text",
	"strings.TrimSpace": "text", "strings.TrimPrefix": "text", "strings.TrimSuffix": "text",
	"strings.HasPrefix": "bool", "strings.HasSuffix": "bool",
	"strings.Contains": "bool", "strings.EqualFold": "bool",
	"strconv.Itoa": "text", "strconv.Quote": "text", "strconv.FormatBool": "text",
	"path.Join": "text", "path.Base": "text", "path.Dir": "text", "path.Ext": "text", "path.Clean": "text",
	"path/filepath.Join": "text", "path/filepath.Base": "text", "path/filepath.Dir": "text",
	"path/filepath.Ext": "text", "path/filepath.Clean": "text",
}

// sysTextFunc gives what a call of a function of sysTextFuncs gives, or "".
func (t *translator) sysTextFunc(c *ast.CallExpr) string {
	fn := t.callee(c)
	if fn == nil || fn.Pkg() == nil || fn.Type().(*types.Signature).Recv() != nil {
		return ""
	}
	return sysTextFuncs[fn.Pkg().Path()+"."+fn.Name()]
}

// sysBuildsText says that a function of the program builds a text, or asks for
// a boolean about one. The calls and sums of skip do not count, but those
// inside them do.
// With stringsOnly, look for a string result, except one given
// directly to fmt.Errorf or errors.New. Include panic arguments in that scan:
// when sysText is true, panicArg can pass a built string to a function that
// uses it as a key.
func (t *translator) sysBuildsText(order []*ast.FuncDecl, skip map[ast.Expr]bool, stringsOnly bool) bool {
	found := false
	errorArg := map[ast.Expr]bool{}
	for _, fd := range order {
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			if e, ok := n.(ast.Expr); ok && (skip[e] || errorArg[e]) {
				return true
			}
			switch n := n.(type) {
			case *ast.CallExpr:
				if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok {
					if b, ok := t.info.Uses[id].(*types.Builtin); ok && b.Name() == "panic" && !stringsOnly {
						return false // the model does not compute the argument (callStmt)
					}
				}
				if t.statCall(n) != nil && !stringsOnly {
					found = true // its error
				}
				k := t.sysTextFunc(n)
				if stringsOnly && k == "text" && sysError(t.info.TypeOf(n)) {
					// Only the error escapes. Still visit each operand: in
					// fmt.Errorf("%s", strings.ToUpper(m[f()])), f can
					// build a key. textCall still evaluates all arguments.
					for _, a := range n.Args {
						errorArg[ast.Unparen(a)] = true
					}
				}
				if k != "" && k != "print" && (!stringsOnly || sysIsString(t.info.TypeOf(n))) {
					found = true
				}
			case *ast.BinaryExpr:
				if tv := t.info.Types[n]; n.Op == token.ADD && tv.Value == nil && sysIsString(tv.Type) {
					found = true
				}
			}
			return !found
		})
	}
	return found
}

func sysIsString(ty types.Type) bool {
	if ty == nil {
		return false
	}
	b, ok := ty.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsString != 0
}

// sysHasText says that a value of the type has a string or an error in it.
func sysHasText(ty types.Type) bool { return sysHasTextSeen(ty, map[types.Type]bool{}) }

func sysHasTextSeen(ty types.Type, seen map[types.Type]bool) bool {
	if sysError(ty) {
		return true
	}
	if seen[ty] {
		return false // a type that has itself in it: the first look finds the text
	}
	seen[ty] = true
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return u.Info()&types.IsString != 0
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if sysHasTextSeen(u.Field(i).Type(), seen) {
				return true
			}
		}
	case *types.Array:
		return sysHasTextSeen(u.Elem(), seen)
	case *types.Slice:
		return sysHasTextSeen(u.Elem(), seen)
	case *types.Map:
		return sysHasTextSeen(u.Key(), seen) || sysHasTextSeen(u.Elem(), seen)
	}
	return false
}

// textCheck rejects the maps with text in their keys, in a program that builds
// text: the model would compare the unknown text with each key, with one answer.
// An unknown error or predicate result cannot be a string key.
// An HTTP server only makes unknown errors. A program that builds no text has
// no unknown string, as the texts of a handler stay in it.
func (sf *sysFunc) textCheck() {
	seen := map[types.Type]bool{}
	ast.Inspect(sf.fd.Body, func(n ast.Node) bool {
		if _, lit := n.(*ast.FuncLit); lit {
			return false // a function of its own
		}
		e, ok := n.(ast.Expr)
		if !ok {
			return true
		}
		ty := sf.t.info.TypeOf(e)
		if ty == nil || seen[ty] {
			return true
		}
		seen[ty] = true
		if m, ok := ty.Underlying().(*types.Map); ok && sysHasText(m.Key()) && (sf.t.sysBuiltString || !sysIsString(m.Key())) {
			sf.errorf(e, "a map with strings as keys, in a program that builds a string or an error (fmt.Sprintf, s + t): the model does not know the text")
		}
		return true
	})
}

// choice gives a boolean that is each of the two: the model takes both ways.
// Channel 0 is closed (see compile), so the two receives are always ready.
func (sf *sysFunc) choice(at ast.Node) string {
	return fmt.Sprintf("(.var %d)", sf.choiceVar(at))
}

func (sf *sysFunc) choiceVar(at ast.Node) int {
	dst, v, ok := sf.tmp(), sf.tmp(), sf.tmp()
	yes, end := sf.newLabel(), sf.newLabel()
	sf.emit(at, fmt.Sprintf(".assign %d (.lit 0)", dst))
	sf.fixups = append(sf.fixups, fixup{at: sf.emit(at, ""), render: func(target func(int) int) string {
		recv := fmt.Sprintf(".recv (.lit 0) %d %d", v, ok)
		return fmt.Sprintf(".select [%s %d, %s %d] none", recv, target(yes), recv, target(end))
	}})
	sf.setLabel(yes)
	sf.emit(at, fmt.Sprintf(".assign %d (.lit 1)", dst))
	sf.setLabel(end)
	return dst
}

// textEq gives x == y for two strings or two errors. withNil says that one of
// them is the constant nil, which no built error is.
func (sf *sysFunc) textEq(x, y string, withNil bool, at ast.Node) string {
	eq := "(.eq " + x + " " + y + ")"
	if !sf.t.sysText || withNil {
		return eq
	}
	dst, end := sf.tmp(), sf.newLabel()
	sf.emit(at, fmt.Sprintf(".assign %d %s", dst, eq))
	// The length of a number is 0, and the one of the unknown text is 1.
	sf.jz(at, "(.add (.len "+x+") (.len "+y+"))", end)
	sf.emit(at, fmt.Sprintf(".assign %d %s", dst, sf.choice(at)))
	sf.setLabel(end)
	return fmt.Sprintf("(.var %d)", dst)
}

// textCall translates a call of a function of sysTextFuncs. stmt says that the
// call is a statement, so nothing uses its results.
func (sf *sysFunc) textCall(c *ast.CallExpr, stmt bool) (string, bool) {
	kind := sf.t.sysTextFunc(c)
	if kind == "" {
		return "", false
	}
	if kind == "print" && !stmt {
		// It has two results, which f(fmt.Println()) gives to f.
		sf.errorf(c, "a use of the results of "+sf.t.callee(c).FullName())
		return "(.lit 0)", true
	}
	sf.textArgs(c, sf.t.callee(c).Pkg().Path())
	if kind == "bool" {
		return sf.choice(c), true
	}
	return unknownText, true
}

// textArgs computes the arguments of a function of sysTextFuncs, or of a method of a
// logger, of the package path.
func (sf *sysFunc) textArgs(c *ast.CallExpr, path string) {
	if c.Ellipsis.IsValid() {
		sf.errorf(c, "a call of "+sf.t.callee(c).FullName()+" with a slice of arguments (args...)")
		return
	}
	if path == "log" {
		sf.t.httpEnvChanges(c, "concurrent logging")
	}
	for _, a := range c.Args {
		tv := sf.t.info.Types[a]
		// A constant of a type with methods, as Value(1), has them in the
		// interface that fmt gets: the check below rejects it (issue #1407).
		if tv.IsNil() || tv.Value != nil && !hasMethods(tv.Type) {
			continue
		}
		if path == "log" && !sysLogArg(tv.Type) {
			sf.errorf(a, "an argument of the type "+types.TypeString(tv.Type, types.RelativeTo(sf.t.pkg))+" of a function of log (only integers, booleans, strings and modeled errors, with no formatting methods of the program)")
			continue
		}
		if path == "fmt" && !fmtPlain(tv.Type) {
			sf.errorf(a, "an argument of the type "+types.TypeString(tv.Type, types.RelativeTo(sf.t.pkg))+" of a function of fmt (only integers, booleans, strings, errors, and arrays, slices, maps and structs of these, with no methods)")
			continue
		}
		// The value is not in the model. A read of shared memory, a call and
		// an index that can be out of range in it are.
		sf.expr(a)
	}
}

func sysLogArg(ty types.Type) bool {
	// Limit logging to scalar values. Formatting a composite can read
	// storage reachable from the argument after its evaluation.
	_, scalar := ty.Underlying().(*types.Basic)
	return (scalar || sysError(ty)) && fmtPlain(ty)
}

// fmtPlain says that fmt prints a value of the type with no call of a method of
// the program, and that the model has the value.
func fmtPlain(ty types.Type) bool { return fmtPlainSeen(ty, map[types.Type]bool{}) }

func fmtPlainSeen(ty types.Type, seen map[types.Type]bool) bool {
	ty = types.Unalias(ty)
	if seen[ty] {
		return true // a type that has itself in it: the first look decides
	}
	seen[ty] = true
	if sysError(ty) {
		return true // the errors of context, and built ones
	}
	if n, ok := ty.(*types.Named); ok && n.NumMethods() > 0 {
		return false
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return u.Info()&(types.IsInteger|types.IsBoolean|types.IsString) != 0
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if u.Field(i).Embedded() || !fmtPlainSeen(u.Field(i).Type(), seen) {
				return false
			}
		}
		return true
	case *types.Array:
		return fmtPlainSeen(u.Elem(), seen)
	case *types.Slice:
		return fmtPlainSeen(u.Elem(), seen)
	case *types.Map:
		return fmtPlainSeen(u.Key(), seen) && fmtPlainSeen(u.Elem(), seen)
	}
	return false
}
