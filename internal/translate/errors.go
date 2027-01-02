package translate

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"slices"
	"sort"
	"strings"
)

// The model of an error value is in lean/Go2Lean/Errors.lean. It keeps the
// errors that an error wraps, and the identity of a sentinel: a
// package-level `var ErrX = errors.New("…")` that no function changes. Its
// identity is its Go import path and its name (sentinelID, issue #776).
// Each other call
// of errors.New makes an error with no identity, so the translator permits
// only nil, sentinels and values of string error types (stringError, which Go
// compares by type and text) as the target of errors.Is and as an operand of
// ==: then the model is exact.
//
// An error type of the package is a struct or a named string with an Error()
// string method. A named string of another package of the program is one too,
// with the dictionary of the model of that package. A pointer error must be a fresh &T{…} of a struct, and a
// *T target of errors.As must not be written through. The translator supplies
// an ErrType dictionary for the Go type.

// stdSentinels are the sentinels of the standard library that the model
// has, with their Lean names.
var stdSentinels = map[string]stdSentinel{
	"strconv.ErrSyntax":      {"Strconv.errSyntax", "strconv.ErrSyntax"},
	"strconv.ErrRange":       {"Strconv.errRange", "strconv.ErrRange"},
	"io.EOF":                 {"Io.eof", "io.EOF"},
	"io.ErrUnexpectedEOF":    {"Io.errUnexpectedEOF", "io.ErrUnexpectedEOF"},
	"io.ErrShortWrite":       {"Io.errShortWrite", "io.ErrShortWrite"},
	"io.ErrShortBuffer":      {"Io.errShortBuffer", "io.ErrShortBuffer"},
	"io.ErrNoProgress":       {"Io.errNoProgress", "io.ErrNoProgress"},
	"io.ErrClosedPipe":       {"Io.errClosedPipe", "io.ErrClosedPipe"},
	"bufio.ErrTooLong":       {"Bufio.errTooLong", "bufio.ErrTooLong"},
	"io/fs.ErrInvalid":       {"Fs.errInvalid", "io/fs.ErrInvalid"},
	"io/fs.ErrPermission":    {"Fs.errPermission", "io/fs.ErrPermission"},
	"io/fs.ErrExist":         {"Fs.errExist", "io/fs.ErrExist"},
	"io/fs.ErrNotExist":      {"Fs.errNotExist", "io/fs.ErrNotExist"},
	"io/fs.ErrClosed":        {"Fs.errClosed", "io/fs.ErrClosed"},
	"os.ErrInvalid":          {"Fs.errInvalid", "io/fs.ErrInvalid"},
	"os.ErrPermission":       {"Fs.errPermission", "io/fs.ErrPermission"},
	"os.ErrExist":            {"Fs.errExist", "io/fs.ErrExist"},
	"os.ErrNotExist":         {"Fs.errNotExist", "io/fs.ErrNotExist"},
	"os.ErrClosed":           {"Fs.errClosed", "io/fs.ErrClosed"},
	"encoding/hex.ErrLength": {"Std.hexErrLength", "encoding/hex.ErrLength"},
	"flag.ErrHelp":           {"Std.flagErrHelp", "flag.ErrHelp"},

	// context.DeadlineExceeded is not an errors.New value: it is a value of
	// the type context.deadlineExceededError, an empty struct that no other
	// package can name. So only the variable has a value equal to it.
	"context.Canceled":            {"Std.contextCanceled", "context.Canceled"},
	"context.DeadlineExceeded":    {"Std.contextDeadlineExceeded", "context.DeadlineExceeded"},
	"net/http.ErrServerClosed":    {"Std.httpErrServerClosed", "net/http.ErrServerClosed"},
	"path/filepath.ErrBadPattern": {"_root_.Go2Lean.FilepathMatch.errBadPattern", "path/filepath.ErrBadPattern"},
}

// stdSentinel is a sentinel of the standard library: its Lean name and its
// identity. os.ErrNotExist is fs.ErrNotExist (the same variable), so they
// have one identity.
type stdSentinel struct{ lean, id string }

// stdErrTypes are the error types of the standard library that the model
// has, by name: only as a pointer (*strconv.NumError, *exec.ExitError), as an errors.As
// target.
var stdErrTypes = map[string]string{
	"strconv.NumError":  "Strconv.NumError",
	"os/exec.ExitError": "Exec.ExitError",
}

// isSentinelInit tells if e is the value of a sentinel (see sentinelText).
func isSentinelInit(info *types.Info, e ast.Expr) bool {
	_, ok := sentinelText(info, e)
	return ok
}

// sentinelText gives the text of the error that e makes, if e is errors.New
// with a constant string, or fmt.Errorf with a constant format and constant
// arguments. The second makes its error with errors.New too, and wraps
// nothing. Its verbs are only plain %d, %s, %v, %t and %%, each with an
// argument of a basic type that it prints: %w wraps an error, and the text of
// %q depends on the Unicode tables of the Go version.
func sentinelText(info *types.Info, e ast.Expr) (string, bool) {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || len(c.Args) == 0 || c.Ellipsis.IsValid() {
		return "", false
	}
	v := info.Types[c.Args[0]].Value
	if v == nil || v.Kind() != constant.String {
		return "", false
	}
	format := constant.StringVal(v)
	if isErrorsNew(info, c) {
		return format, len(c.Args) == 1
	}
	if !isPkgFunc(info, c, "fmt", "Errorf") {
		return "", false
	}
	var b strings.Builder
	args := c.Args[1:]
	for i := 0; i < len(format); i++ {
		if format[i] != '%' {
			b.WriteByte(format[i])
			continue
		}
		i++
		if i == len(format) {
			return "", false
		}
		if format[i] == '%' {
			b.WriteByte('%')
			continue
		}
		if len(args) == 0 {
			return "", false
		}
		text, ok := constantText(info, args[0], format[i])
		if !ok {
			return "", false
		}
		b.WriteString(text)
		args = args[1:]
	}
	return b.String(), len(args) == 0
}

// constantText gives the text of the constant e with the plain verb %d, %s,
// %v or %t. A constant of a named type can have a String method, and a rune or
// a uintptr is an integer, as for fmt.
func constantText(info *types.Info, e ast.Expr, verb byte) (string, bool) {
	tv := info.Types[e]
	basic, ok := types.Unalias(tv.Type).(*types.Basic)
	if !ok || tv.Value == nil {
		return "", false
	}
	switch kind := basic.Info(); {
	case kind&types.IsInteger != 0 && (verb == 'd' || verb == 'v'):
		n := constant.ToInt(tv.Value)
		return n.ExactString(), n.Kind() == constant.Int
	case kind&types.IsString != 0 && (verb == 's' || verb == 'v') && tv.Value.Kind() == constant.String:
		return constant.StringVal(tv.Value), true
	case kind&types.IsBoolean != 0 && (verb == 't' || verb == 'v'):
		return tv.Value.ExactString(), true
	}
	return "", false
}

// sentinelID gives the identity of a sentinel or an error type of the
// package: its Go import path and its name, as for the standard library
// ("io.EOF", "strconv.NumError"). The Lean namespace is not enough: it
// follows the directory, so a package in a directory io of the module
// would have the identity of io.EOF (issue #776). Two packages of a
// program have two import paths, and a package of a module cannot have the
// path of a package of the standard library. If the import path is not
// known, the identity starts with "local:", which no path has. With -lib
// (a copy of a package in std/ translated into the library), the path is
// the one of the copy (github.com/kitproj/go2lean/std/x), not x: a sentinel
// that a library model gets that way would not be the one of the standard
// library, whose identities are fixed in stdSentinels.
func (t *translator) sentinelID(obj types.Object) string {
	return pkgIdentity(t.opts.sourcePkgPath, t.names().Namespace) + "." + obj.Name()
}

// pkgIdentity gives the part of an identity for a package: its import
// path (from go list), or "local:" and its Lean namespace if the path is
// not known (Options.PkgPath is a layout option, not always the path).
func pkgIdentity(sourcePath, namespace string) string {
	if sourcePath != "" {
		return sourcePath
	}
	return "local:" + namespace
}

// sentinel gives the Lean value and the identity of e if e names a
// sentinel: a package-level variable of the package that pkgVars accepted
// with an errors.New value, or a sentinel of the standard library.
func (t *translator) sentinel(e ast.Expr) (lean, id string, ok bool) {
	return t.sentinelIn(t.info, e)
}

// sentinelAlias gives the identity of the sentinel that e, the value of an error
// variable, names: var ErrEOF = io.EOF. The variable has the value of the sentinel, so it
// has its identity: errors.Is and == do not tell them apart. The sentinels of the
// package that e can name must be in t.sentinels or t.aliases already.
func (t *translator) sentinelAlias(e ast.Expr) (id string, ok bool) {
	_, id, ok = t.sentinel(e)
	return id, ok
}

// sentinelIn is sentinel with the types of info (a contract has its own).
func (t *translator) sentinelIn(info *types.Info, e ast.Expr) (lean, id string, ok bool) {
	var obj types.Object
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		obj = info.Uses[x]
	case *ast.SelectorExpr:
		if _, isSel := info.Selections[x]; isSel {
			return "", "", false
		}
		obj = info.Uses[x.Sel]
	}
	if obj == nil || obj.Pkg() == nil {
		return "", "", false
	}
	if obj.Pkg() == t.pkg {
		if id := t.aliases[obj]; id != "" {
			return t.qualified(obj.Name()), id, true
		}
		if !t.sentinels[obj] {
			return "", "", false
		}
		return t.qualified(obj.Name()), t.sentinelID(obj), true
	}
	key := obj.Pkg().Path() + "." + obj.Name()
	if ss, ok := stdSentinels[key]; ok {
		if info != t.info && t.cur != nil { // in a contract (checkStdSentinels has the code)
			t.rejectStdSentinel(t.cur, "a contract with "+key)
		}
		return ss.lean, ss.id, true
	}
	// A sentinel of another package of the program, which the model of
	// that package has (issue #146).
	if v, isV := obj.(*types.Var); isV && t.isDep(obj.Pkg()) {
		m := t.depModelOf(v)
		if m.err == nil && m.sentinels[v.Name()] != "" {
			if l, id, _, ok := t.depVar(e, v); ok {
				return l, id, true
			}
		}
		if info == t.info && isError(v.Type()) && m.varWhy[v.Name()] != "" {
			// An error variable that is not a constant: say why (the
			// place of the write), before the caller says that it is not
			// a sentinel.
			t.depVar(e, v)
		}
	}
	return "", "", false
}

// stringError gives the error type of e if e is a value of a named string
// type that is an error type (type Error string): one of the package, or of
// another package of the program. As an error, Go compares it with == by its
// type and its text (Err.isStr), so the model needs no identity for it.
func (t *translator) stringError(info *types.Info, e ast.Expr) (errRef, bool) {
	ty := info.Types[e].Type
	if ty == nil || !isString(ty) {
		return errRef{}, false
	}
	ref, ok := t.errRefOf(ty)
	return ref, ok && ref.tn != nil && (ref.tn.Pkg() != t.pkg || t.errTypeProblem(ref.tn) == "")
}

// isStringError gives the call of fn (Err.isStr for ==, or Err.hasStr for
// errors.Is) for the error err and the value x of the type ref.
func (r errRef) isStringError(fn, err, x string) string {
	return "(" + fn + " " + atom(err) + " (" + r.typedCall("ErrType.name") + ") " + atom(x) + ")"
}

// errTarget translates the target of errors.Is: nil or a sentinel.
func (t *translator) errTarget(e ast.Expr) (string, bool) {
	if isNil(t.info, e) {
		return "none", true
	}
	if l, _, ok := t.sentinel(e); ok {
		return l, true
	}
	return t.unsupportedIn(e, "a target of errors.Is that is not nil, a package-level variable with an errors.New value or a value of a string error type (each errors.New makes a new error, which the model cannot compare)", issueErrors), false
}

// errorsCall translates errors.Is, errors.Unwrap and errors.Join, or gives
// ok false if c is not a call of one of them. A call of errors.As that the
// statement translated before (hoistAs) gives its result.
func (f *funcCtx) errorsCall(c *ast.CallExpr) (string, bool) {
	t := f.t
	errT := types.Universe.Lookup("error").Type()
	switch {
	case isPkgFunc(t.info, c, "errors", "Is"):
		if !isNil(t.info, c.Args[1]) {
			t.checkTreeCall(c, "Is")
		}
		if ref, ok := t.stringError(t.info, c.Args[1]); ok {
			err := f.valueAs(c.Args[0], errT)
			return ref.isStringError("Err.hasStr", err, f.value(c.Args[1])), true
		}
		target, ok := t.errTarget(c.Args[1])
		if !ok {
			return target, true
		}
		return "(← Std.errorsIs " + atom(f.valueAs(c.Args[0], errT)) + " " + target + ")", true
	case isPkgFunc(t.info, c, "errors", "Unwrap"):
		t.checkTreeCall(c, "Unwrap")
		return "(← Std.errorsUnwrap " + atom(f.valueAs(c.Args[0], errT)) + ")", true
	case isPkgFunc(t.info, c, "errors", "Join"):
		if c.Ellipsis.IsValid() {
			return "(← Std.errorsJoin " + atom(f.value(c.Args[0])) + ".data.toList)", true
		}
		var args []string
		for _, a := range c.Args {
			args = append(args, f.valueAs(a, errT))
		}
		return "(← Std.errorsJoin [" + strings.Join(args, ", ") + "])", true
	case isPkgFunc(t.info, c, "errors", "As"):
		if r, ok := f.hoisted[c]; ok {
			return r, true
		}
		return t.unsupportedIn(c, "errors.As other than as the condition of an if, the only expression of a case of a switch with no tag, the value of an assignment, a statement, or a returned value", issueErrors), true
	}
	return "", false
}

// errorsAsIn gives the call of errors.As that e is, or that e is ! of, or
// nil.
func (t *translator) errorsAsIn(e ast.Expr) *ast.CallExpr {
	x := ast.Unparen(e)
	if u, ok := x.(*ast.UnaryExpr); ok && u.Op == token.NOT {
		x = ast.Unparen(u.X)
	}
	c, ok := x.(*ast.CallExpr)
	if !ok || !isPkgFunc(t.info, c, "errors", "As") {
		return nil
	}
	return c
}

// hoistAs translates a call of errors.As that is e, or !e, before the
// statement that has it: the call, and the write of the target. The call
// in e then gives the result (errorsCall).
func (f *funcCtx) hoistAs(e ast.Expr, ind int) {
	t := f.t
	c := t.errorsAsIn(e)
	if c == nil {
		return
	}
	t.checkTreeCall(c, "As")
	target, ok := f.asTarget(c)
	if !ok {
		if f.hoisted == nil {
			f.hoisted = map[*ast.CallExpr]string{}
		}
		f.hoisted[c] = "sorry"
		return
	}
	if f.hoisted == nil {
		f.hoisted = map[*ast.CallExpr]string{}
	}
	ref, _ := t.errRefOf(t.info.Types[target].Type)
	r := f.tmp("as")
	errT := types.Universe.Lookup("error").Type()
	fn := "Std.errorsAs"
	if ref.ptr {
		fn = "Std.errorsAsPtr"
	}
	f.line(ind, fmt.Sprintf("let %s ← %s %s %s", r, ref.typedCall(fn),
		atom(f.valueAs(c.Args[0], errT)), atom(f.value(target))))
	f.assign(target, r+".2", ind)
	f.hoisted[c] = r + ".1"
}

// asTarget checks the target of errors.As: &v, for a local variable v of an
// error type of the package.
func (f *funcCtx) asTarget(c *ast.CallExpr) (*ast.Ident, bool) {
	t := f.t
	u, ok := ast.Unparen(c.Args[1]).(*ast.UnaryExpr)
	var id *ast.Ident
	if ok && u.Op == token.AND {
		id, _ = ast.Unparen(u.X).(*ast.Ident)
	}
	if id == nil {
		t.unsupportedIn(c.Args[1], "a target of errors.As that is not &v for a local variable v", issueErrors)
		return nil, false
	}
	if _, local := f.names[t.info.Uses[id]]; !local {
		t.unsupportedIn(c.Args[1], "a target of errors.As that is not &v for a local variable v", issueErrors)
		return nil, false
	}
	ty := t.info.Types[id].Type
	ref, ok := t.errRefOf(ty)
	if !ok {
		t.unsupportedIn(c.Args[1], "errors.As with a target of type "+types.TypeString(ty, t.qualifier)+
			" (only local structs and named strings with an Error() string method, pointers to those structs, *strconv.NumError and *exec.ExitError)", issueErrors)
		return nil, false
	}
	if ref.tn != nil && !t.checkErrType(ref.tn, c.Args[1]) {
		return nil, false
	}
	if ref.ptr && !f.checkTargetUses(id) {
		return nil, false
	}
	return id, true
}

// checkTargetUses checks the uses of a variable v of type *T that is the
// target of errors.As. In Go, v then points to the value that the error
// holds, and the model gives v a copy. So the translator permits only the
// uses that cannot tell the difference: v == nil, v != nil, a read of a
// field of v, a call of a method of v that does not write its receiver,
// and an assignment to v.
func (f *funcCtx) checkTargetUses(id *ast.Ident) bool {
	t := f.t
	obj := t.info.Uses[id]
	var stack []ast.Node
	ok := true
	bad := func(n ast.Node) {
		if ok {
			t.unsupportedIn(n, "a use of "+id.Name+", the target of errors.As, that can write through it or copy it: "+
				"the model gives it a copy of the value that the error holds (permitted: "+id.Name+" == nil, "+id.Name+" != nil, "+
				"a read of a field, a call of a method that does not write its receiver, and an assignment to "+id.Name+")", issueErrors)
		}
		ok = false
	}
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		i, isID := n.(*ast.Ident)
		if !isID || t.info.Uses[i] != obj || len(stack) < 2 {
			return true
		}
		up := func(k int) ast.Node {
			if len(stack)-1-k >= 0 {
				return stack[len(stack)-1-k]
			}
			return nil
		}
		switch p := up(1).(type) {
		case *ast.UnaryExpr:
			// &v, as the target of errors.As.
			if c, isCall := up(2).(*ast.CallExpr); !(p.Op == token.AND && isCall && isPkgFunc(t.info, c, "errors", "As")) {
				bad(i)
			}
		case *ast.BinaryExpr:
			other := p.X
			if other == ast.Expr(i) {
				other = p.Y
			}
			if !((p.Op == token.EQL || p.Op == token.NEQ) && isNil(t.info, other)) {
				bad(i)
			}
		case *ast.AssignStmt:
			for _, r := range p.Rhs {
				if r == ast.Expr(i) {
					bad(i)
				}
			}
		case *ast.ParenExpr:
			bad(i)
		case *ast.SelectorExpr:
			if p.X != ast.Expr(i) {
				return true
			}
			sel, isSel := t.info.Selections[p]
			if !isSel {
				bad(i)
				return true
			}
			if sel.Kind() == types.MethodVal {
				fn, _ := sel.Obj().(*types.Func)
				if fn == nil || slices.Contains(t.inoutOf(fn), 0) {
					bad(i)
				}
				if _, isCall := up(2).(*ast.CallExpr); !isCall {
					bad(i)
				}
				return true
			}
			// A field: it must not be written or have its address taken.
			var cur ast.Expr = p
			k := 2
			for {
				switch q := up(k).(type) {
				case *ast.IndexExpr:
					if q.X != cur {
						k = -1
					}
					cur = q
				case *ast.SelectorExpr:
					cur = q
				case *ast.ParenExpr:
					cur = q
				case *ast.StarExpr:
					cur = q
				case *ast.UnaryExpr:
					if q.Op == token.AND {
						bad(i)
					}
					k = -1
				case *ast.AssignStmt:
					for _, l := range q.Lhs {
						if l == cur {
							bad(i)
						}
					}
					k = -1
				case *ast.IncDecStmt:
					bad(i)
					k = -1
				default:
					k = -1
				}
				if k < 0 {
					break
				}
				k++
			}
		default:
			bad(i)
		}
		return true
	})
	return ok
}

// errRef is an error type that errors.As and a conversion to error can
// use: a struct or named string of the package, a named string of another
// package of the program, or a supported pointer.
type errRef struct {
	tn   *types.TypeName // the type of the program, or nil
	lean string          // its Lean name
	ptr  bool            // a pointer to it
	dict string          // explicit ErrType dictionary, or empty to infer it
}

// typedCall gives a function expecting an explicit error type argument.
func (r errRef) typedCall(fn string) string {
	if r.dict != "" {
		return "@" + fn + " " + r.lean + " " + r.dict
	}
	return fn + " " + r.lean
}

// conversion gives the function that boxes a value or a fresh pointer.
func (r errRef) conversion(fn string) string {
	if r.dict != "" {
		return r.typedCall(fn)
	}
	return fn
}

// errRefOf gives the error type that ty is, as a value or as a pointer:
// the method set of ty must have Error() string (a type with a pointer
// receiver is an error only as a pointer).
func (t *translator) errRefOf(ty types.Type) (errRef, bool) {
	ty = types.Unalias(ty)
	ptr := false
	if p, ok := ty.(*types.Pointer); ok {
		ptr = true
		ty = types.Unalias(p.Elem())
	}
	named, ok := ty.(*types.Named)
	if !ok || named.Obj().Pkg() == nil {
		return errRef{}, false
	}
	if named.Obj().Pkg() != t.pkg {
		if l, ok := stdErrTypes[named.Obj().Pkg().Path()+"."+named.Obj().Name()]; ok && ptr {
			return errRef{lean: l, ptr: true}, true
		}
		// A named string of another package of the program: the model of
		// that package has its dictionary, if it supports the type.
		if p := named.Obj().Pkg(); !ptr && isString(named) && named.TypeArgs().Len() == 0 && t.isDep(p) {
			if m := t.depModelOf(named.Obj()); m.err == nil && m.stringErrors[named.Obj().Name()] {
				t.useDep(p)
				l := t.depModule(p) + "." + leanName(named.Obj().Name())
				return errRef{tn: named.Obj(), lean: l, dict: l + ".errType"}, true
			}
		}
		return errRef{}, false
	}
	if named.TypeParams().Len() > 0 {
		return errRef{}, false
	}
	if _, ok := named.Underlying().(*types.Struct); !ok && (ptr || !isString(named)) {
		return errRef{}, false
	}
	var recv types.Type = named
	if ptr {
		recv = types.NewPointer(named)
	}
	if !types.Implements(recv, types.Universe.Lookup("error").Type().Underlying().(*types.Interface)) {
		return errRef{}, false
	}
	ref := errRef{tn: named.Obj(), lean: leanName(named.Obj().Name()), ptr: ptr}
	if isString(named) {
		// A named string and GoString are definitionally equal in Lean.
		ref.lean = t.typeRef(named.Obj().Name())
		ref.dict = ref.lean + ".errType"
	} else if ptr && errSplitUnwrap(named.Obj()) {
		ref.lean = t.typeRef(named.Obj().Name())
		ref.dict = ref.lean + ".errTypePtr.dictionary"
	}
	return ref, true
}

// errTypeOf gives the error type of the package that ty is, or that ty is
// a pointer to: a non-generic struct or a named string with an Error()
// string method. Only struct errors support a pointer receiver.
func (t *translator) errTypeOf(ty types.Type) *types.TypeName {
	ty = types.Unalias(ty)
	p, ptr := ty.(*types.Pointer)
	if ptr {
		ty = types.Unalias(p.Elem())
	}
	named, ok := ty.(*types.Named)
	if !ok || named.Obj().Pkg() != t.pkg || named.TypeParams().Len() > 0 {
		return nil
	}
	errI := types.Universe.Lookup("error").Type().Underlying().(*types.Interface)
	switch named.Underlying().(type) {
	case *types.Struct:
		if types.Implements(types.NewPointer(named), errI) {
			return named.Obj()
		}
	case *types.Basic:
		if !ptr && isString(named) && types.Implements(named, errI) {
			return named.Obj()
		}
	}
	return nil
}

// isErrType tells if ty is an error type of the package (errTypeOf), or a
// string error type of another package of the program.
func (t *translator) isErrType(ty types.Type) bool {
	if t.errTypeOf(ty) != nil {
		return true
	}
	ref, ok := t.errRefOf(ty)
	return ok && ref.tn != nil
}

// errMethod gives the method name of the type tn, or nil.
func errMethod(tn *types.TypeName, name string) *types.Func {
	// A named string is boxed as a value, whose method set excludes
	// methods with pointer receivers.
	obj, _, _ := types.LookupFieldOrMethod(tn.Type(), !isString(tn.Type()), tn.Pkg(), name)
	fn, _ := obj.(*types.Func)
	return fn
}

// errSplitUnwrap tells if both T and *T implement error, and only *T
// implements Unwrap. Boxed T must not unwrap (issue #686).
func errSplitUnwrap(tn *types.TypeName) bool {
	if !types.Implements(tn.Type(), errorIface()) || errMethod(tn, "Unwrap") == nil {
		return false
	}
	return types.NewMethodSet(tn.Type()).Lookup(tn.Pkg(), "Unwrap") == nil
}

// errTypeProblem tells what the model does not support in an error type,
// or "".
func (t *translator) errTypeProblem(tn *types.TypeName) string {
	if st, ok := tn.Type().Underlying().(*types.Struct); ok {
		for i := 0; i < st.NumFields(); i++ {
			fl := st.Field(i)
			if isError(fl.Type()) {
				continue
			}
			if s := t.errSliceType(fl.Type()); s != nil {
				if why := t.errSliceProblem(s, fl); why != "" {
					return "an error type with a field of type *" + s.Name() + ": the model has the slice as a value, and go2lean cannot show that nothing writes it (issue #1630): " + why
				}
				continue
			}
			if _, ok := errFieldCtor(fl.Type()); !ok {
				return "an error type with a field of type " + types.TypeString(fl.Type(), t.qualifier) + " (only integers, bool, string, error and a pointer to an unexported slice type of uintptr, uint or uint64)"
			}
		}
	}
	for _, m := range []string{"Is", "As"} {
		if errMethod(tn, m) != nil {
			return "an error type with an " + m + " method"
		}
	}
	if u := errMethod(tn, "Unwrap"); u != nil {
		sig := u.Type().(*types.Signature)
		if sig.Params().Len() != 0 || sig.Results().Len() != 1 || !isError(sig.Results().At(0).Type()) {
			return "an error type with an Unwrap method that is not Unwrap() error (the model has no Unwrap() []error)"
		}
	}
	for _, m := range []string{"Error", "Unwrap"} {
		if fd := t.methodDecl(tn, m); fd != nil && t.toleratesPanic(fd) != "" {
			return "an error type with a " + m + " method that can panic (" + t.toleratesPanic(fd) + ")"
		}
		if fd := t.methodDecl(tn, m); fd != nil {
			if req := errMethodRequires(t, fd); req != "" {
				if why := t.errCondProblem(tn); why != "" {
					return "an error type with a " + m + " method with //lean:requires " + req + ": the model reads the method for every value that the program can have as an error, and its proof shows that it does not panic only under the precondition (issue #657, issue #1630). That needs a check of each value where it becomes an error, and go2lean cannot check them all: " + why
				}
			}
		}
		if fn := errMethod(tn, m); fn != nil && slices.Contains(t.inout[fn.Origin()], 0) {
			return "an error type with a " + m + " method that writes its receiver"
		}
		if fn := errMethod(tn, m); fn != nil {
			if effect := t.heapEff[fn.Origin()]; effect != nil && effect.imports {
				return "an error type whose " + m + " method uses imported heap state"
			}
		}
		if fn := errMethod(tn, m); fn != nil && t.inputs[fn.Origin()] {
			return "an error type whose " + m + " method reads an input (the clock, a file, a reader, the order of a map, or s == nil for a slice s that can be empty: issue #138)"
		}
		if fn := errMethod(tn, m); fn != nil && t.heapFuncs[fn.Origin()] {
			return "an error type whose " + m + " method uses a //lean:heap node or a package-level variable that changes (the model has the text of an error as a value, from the place where the program makes the error: issue #827)"
		}
	}
	return ""
}

// checkErrType reports what the model does not support in an error type. The
// model of another package has a dictionary only for a type that it supports.
func (t *translator) checkErrType(tn *types.TypeName, at ast.Node) bool {
	if tn.Pkg() != t.pkg {
		return true
	}
	if p := t.errTypeProblem(tn); p != "" {
		t.unsupportedIn(at, p, issueErrors)
		return false
	}
	if t.noErrType[tn] != nil {
		if t.noErrSaid[at.Pos()] {
			return false
		}
		if t.noErrSaid == nil {
			t.noErrSaid = map[token.Pos]bool{}
		}
		t.noErrSaid[at.Pos()] = true // fmt.Errorf can look at an argument more than once
		t.unsupportedIn(at, "a value of the error type "+tn.Name()+" here: its Error or Unwrap method makes or asserts such an error itself, directly or through what it calls, or does not translate (the model needs these methods before it can have a value of the type as an error)", issueErrors)
		return false
	}
	return true
}

// errMethodRequires gives the text of a //lean:requires line of the Error or
// Unwrap method fd that the ErrType instance cannot hold, or "". The instance
// reads the method with GoM.valueD for every value of the type, so a
// precondition would let a panic become the default value (issue #657). The
// one precondition that it holds is that a pointer receiver is not nil: the
// instance passes some x.
func errMethodRequires(t *translator, fd *ast.FuncDecl) string {
	if fd.Doc == nil {
		return ""
	}
	recv := ""
	if fd.Recv != nil && len(fd.Recv.List) == 1 && len(fd.Recv.List[0].Names) == 1 {
		if _, ptr := ast.Unparen(fd.Recv.List[0].Type).(*ast.StarExpr); ptr {
			recv = fd.Recv.List[0].Names[0].Name
		}
	}
	for _, d := range t.directives(fd.Doc) {
		if d.kind != "requires" {
			continue
		}
		// nil must be the predeclared nil (no declaration of the package hides it).
		if recv != "" && recv != "_" && t.pkg.Scope().Lookup("nil") == nil && isNotNil(d.text, recv) {
			continue
		}
		return d.text
	}
	return ""
}

// isNotNil tells if the expression s is name != nil or nil != name.
func isNotNil(s, name string) bool {
	e, err := parser.ParseExpr(s)
	if err != nil {
		return false
	}
	b, ok := ast.Unparen(e).(*ast.BinaryExpr)
	if !ok || b.Op != token.NEQ {
		return false
	}
	is := func(x ast.Expr, n string) bool {
		id, ok := ast.Unparen(x).(*ast.Ident)
		return ok && id.Name == n
	}
	return is(b.X, name) && is(b.Y, "nil") || is(b.X, "nil") && is(b.Y, name)
}

// docHas tells if a doc comment has the directive s ("//lean:trusted"), also
// with text after it (cutDirective).
func docHas(g *ast.CommentGroup, s string) bool {
	if g == nil {
		return false
	}
	for _, c := range g.List {
		if kind, _, ok := cutDirective(c); ok && "//lean:"+kind == s {
			return true
		}
	}
	return false
}

// methodDecl gives the declaration of the method name of tn, or nil.
func (t *translator) methodDecl(tn *types.TypeName, name string) *ast.FuncDecl {
	fn := errMethod(tn, name)
	if fn == nil {
		return nil
	}
	for _, f := range t.files {
		for _, d := range f.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && t.info.Defs[fd.Name] == fn {
				return fd
			}
		}
	}
	return nil
}

// errFieldCtor gives the ErrField constructor for a field type.
func errFieldCtor(ty types.Type) (string, bool) {
	b, ok := ty.Underlying().(*types.Basic)
	if !ok {
		return "", false
	}
	switch b.Kind() {
	case types.Bool:
		return "bool", true
	case types.String:
		return "str", true
	case types.Int, types.Int64:
		return "int64", true
	case types.Int8:
		return "int8", true
	case types.Int16:
		return "int16", true
	case types.Int32:
		return "int32", true
	case types.Uint, types.Uint64, types.Uintptr:
		return "uint64", true
	case types.Uint8:
		return "uint8", true
	case types.Uint16:
		return "uint16", true
	case types.Uint32:
		return "uint32", true
	}
	return "", false
}

// errMethods gives the Error and Unwrap methods of the error types of the
// package that the model supports, by type.
func (t *translator) errMethods() map[*types.TypeName][]*types.Func {
	out := map[*types.TypeName][]*types.Func{}
	scope := t.pkg.Scope()
	for _, n := range scope.Names() {
		tn, ok := scope.Lookup(n).(*types.TypeName)
		if !ok || t.errTypeOf(tn.Type()) != tn || t.errTypeProblem(tn) != "" {
			continue
		}
		for _, m := range []string{"Error", "Unwrap"} {
			if fn := errMethod(tn, m); fn != nil {
				out[tn] = append(out[tn], fn)
			}
		}
	}
	return out
}

// errTypeInstance makes the ErrType instance of an error type.
func (t *translator) errTypeInstance(tn *types.TypeName) string {
	name := leanName(tn.Name())
	var fields, errs, fpats, epats, inits []string
	st, isStruct := tn.Type().Underlying().(*types.Struct)
	for i := 0; isStruct && i < st.NumFields(); i++ {
		fl := st.Field(i)
		fn := leanField(fl.Name())
		if isError(fl.Type()) {
			v := fmt.Sprintf("e%d", len(errs))
			errs = append(errs, "x."+fn)
			epats = append(epats, v)
			inits = append(inits, fn+" := "+v)
			continue
		}
		ctor, _ := errFieldCtor(fl.Type())
		if t.errSliceType(fl.Type()) != nil {
			ctor = "words" // errTypeProblem checks it
		}
		v := fmt.Sprintf("f%d", len(fields))
		fields = append(fields, "."+ctor+" x."+fn)
		fpats = append(fpats, "."+ctor+" "+v)
		inits = append(inits, fn+" := "+v)
	}
	var b strings.Builder
	fmt.Fprintf(&b, "\n/-- `%s` is an error type: a value of it can be an `error`, and `errors.As` can find it. -/\n", tn.Name())
	value := "{ " + strings.Join(inits, ", ") + " }"
	if isStruct {
		fmt.Fprintf(&b, "instance : ErrType %s where\n", name)
	} else {
		fmt.Fprintf(&b, "def %s.errType : ErrType %s where\n", name, name)
		fields = []string{".str x"}
		fpats = []string{".str x"}
		value = "x"
	}
	fmt.Fprintf(&b, "  name := %q\n", t.sentinelID(tn))
	fmt.Fprintf(&b, "  fields x := [%s]\n", strings.Join(fields, ", "))
	fmt.Fprintf(&b, "  errs x := [%s]\n", strings.Join(errs, ", "))
	fmt.Fprintf(&b, "  ofFields fs es := match fs, es with\n")
	fmt.Fprintf(&b, "    | [%s], [%s] => some %s\n", strings.Join(fpats, ", "), strings.Join(epats, ", "), value)
	b.WriteString("    | _, _ => none\n")
	b.WriteString("  ofFields_fields _ := rfl\n")
	errCall := "(" + name + "." + t.methodName(tn.Type().(*types.Named), "Error") + " " + t.recvArg(tn, "Error") + ").valueD default"
	fmt.Fprintf(&b, "  error x := %s\n", errCall)
	unwrap := "none"
	unwrapCall := "none"
	if fn := errMethod(tn, "Unwrap"); fn != nil {
		unwrapCall = "(" + name + "." + t.methodName(tn.Type().(*types.Named), "Unwrap") + " " + t.recvArg(tn, "Unwrap") + ").valueD none"
	}
	splitUnwrap := isStruct && errSplitUnwrap(tn)
	if !splitUnwrap {
		unwrap = unwrapCall
	}
	fmt.Fprintf(&b, "  unwrap x := %s\n", unwrap)
	if splitUnwrap {
		fmt.Fprintf(&b, "\n/-- The pointer method set includes `Unwrap`. -/\n@[instance_reducible] def %s.errTypePtr.dictionary : ErrType %s :=\n", name, name)
		fmt.Fprintf(&b, "  { (inferInstance : ErrType %s) with unwrap := fun x => %s }\n", name, unwrapCall)
		ptrRef := errRef{lean: name, dict: name + ".errTypePtr.dictionary"}
		writeErrTypeLemmas(&b, name+".errTypePtr.model", ptrRef, t.sentinelID(tn), errCall, unwrapCall)
	}
	if t.errCond(tn) {
		var conds []string
		for _, m := range []string{"Error", "Unwrap"} {
			fn := errMethod(tn, m)
			if fn == nil || t.errPre[fn] == nil || t.errPre[fn].Pre == "True" {
				continue
			}
			conds = append(conds, "(fun "+t.errPre[fn].Params[0]+" : "+recvLean(name, t.recvArg(tn, m))+" => "+t.errPre[fn].Pre+") "+t.recvArg(tn, m))
		}
		fmt.Fprintf(&b, "\n/-- The values of `%s` for which `Error` and `Unwrap` do not panic (their `//lean:requires`). The model checks it where a value becomes an `error`. -/\nabbrev %s.errType_ok (x : %s) : Prop :=\n  %s\n", tn.Name(), name, name, strings.Join(conds, " ∧ "))
	}
	// The proofs read the name, the text and the wrapped error.
	ref := errRef{tn: tn, lean: name}
	if !isStruct {
		ref.dict = name + ".errType"
	}
	writeErrTypeLemmas(&b, name+".errType", ref, t.sentinelID(tn), errCall, unwrap)
	if !isStruct {
		// == and errors.Is compare the text (Err.isStr).
		fmt.Fprintf(&b, "\n@[simp, go_simp] theorem %s.errType_isText (x : %s) (s : GoString) :\n    ErrField.isText (%s x) (%s x) s = decide (x = s) := rfl\n",
			name, name, ref.typedCall("ErrType.fields"), ref.typedCall("ErrType.errs"))
	}
	return b.String()
}

func writeErrTypeLemmas(b *strings.Builder, prefix string, ref errRef, id, errCall, unwrap string) {
	fmt.Fprintf(b, "\n@[simp, go_simp] theorem %s_name : %s = %q := rfl\n", prefix, ref.typedCall("ErrType.name"), id)
	errorFn, unwrapFn := "ErrType.error", "ErrType.unwrap"
	if ref.dict != "" {
		errorFn, unwrapFn = ref.typedCall(errorFn), ref.typedCall(unwrapFn)
	}
	fmt.Fprintf(b, "\n@[simp, go_simp] theorem %s_error (x : %s) :\n    %s x = %s := rfl\n", prefix, ref.lean, errorFn, errCall)
	fmt.Fprintf(b, "\n@[simp, go_simp] theorem %s_unwrap (x : %s) :\n    %s x = %s := rfl\n", prefix, ref.lean, unwrapFn, unwrap)
}

// recvArg gives the receiver argument of the method m of tn for the value x:
// x, or some x for a method on a pointer receiver.
func (t *translator) recvArg(tn *types.TypeName, m string) string {
	if fn := errMethod(tn, m); fn != nil {
		if _, ptr := fn.Type().(*types.Signature).Recv().Type().(*types.Pointer); ptr {
			return "(some x)"
		}
	}
	return "x"
}

// recvLean gives the Lean type of the receiver arg (recvArg) of a method of the
// type name.
func recvLean(name, arg string) string {
	if arg == "x" {
		return name
	}
	return "Option " + name
}

// toError translates a value of an error type of the package as an error.
// A pointer *T must be &T{…}: a new pointer with one owner (a variable
// could be a second name for the value, which the model cannot show, and a
// nil *T in an error is not nil).
func (f *funcCtx) toError(e ast.Expr, from types.Type) string {
	t := f.t
	ref, ok := t.errRefOf(from)
	if !ok || ref.tn == nil {
		return t.unsupportedIn(e, "a value of type "+types.TypeString(from, t.qualifier)+
			" as an error (only struct types of the package and named string types of the program with an Error() string method, and &T{…} for structs)", issueErrors)
	}
	if !t.checkErrType(ref.tn, e) {
		return "sorry"
	}
	if ref.ptr {
		u, isU := ast.Unparen(e).(*ast.UnaryExpr)
		if isU && u.Op == token.AND {
			if lit, isLit := ast.Unparen(u.X).(*ast.CompositeLit); isLit {
				if t.errCond(ref.tn) {
					return "(← toErrIf " + ref.lean + ".errType_ok " + atom(ref.conversion("toErrPtr")) + " " + atom(f.compositeLit(lit)) + ")"
				}
				return "(" + ref.conversion("toErrPtr") + " " + atom(f.compositeLit(lit)) + ")"
			}
		}
		return t.unsupportedIn(e, "a pointer as an error that is not &T{…} (a variable is a second name for the value; "+
			"a nil pointer in an error is not a nil error)", issueErrors)
	}
	if t.errCond(ref.tn) {
		return "(← toErrIf " + ref.lean + ".errType_ok " + atom(ref.conversion("toErr")) + " " + atom(f.value(e)) + ")"
	}
	return "(" + ref.conversion("toErr") + " " + atom(f.value(e)) + ")"
}

// containsError tells if a type contains an error value.
func containsError(ty types.Type, seen map[types.Type]bool) bool {
	if isError(ty) {
		return true
	}
	switch u := ty.(type) {
	case *types.Pointer:
		return containsError(u.Elem(), seen)
	case *types.Slice:
		return containsError(u.Elem(), seen)
	case *types.Array:
		return containsError(u.Elem(), seen)
	case *types.Named:
		if seen[u] {
			return false
		}
		seen[u] = true
		return containsError(u.Underlying(), seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if containsError(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}

// sortedTypeNames gives the keys of m in the order of their names.
func sortedTypeNames(m map[*types.TypeName][]*types.Func) []*types.TypeName {
	var out []*types.TypeName
	for tn := range m {
		out = append(out, tn)
	}
	sort.Slice(out, func(i, j int) bool { return out[i].Name() < out[j].Name() })
	return out
}
