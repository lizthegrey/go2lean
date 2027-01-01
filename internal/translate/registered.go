package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"
)

// Code of the program that the standard library runs because other code of the
// program registered it (issue #1399): log.Print runs the Write of the writer
// that log.SetOutput got. The model of such a call changes nothing of the
// program, so the registered code must not change the state, or memory that the
// translated code has. Each function of the program can register it, also one
// that go2lean leaves out of the model, such as an init function.

// library is a set of the parts of the standard library that keep code of the
// program and run it in a call that has a model.
type library uint16

const (
	logOutput  library = 1 << iota // log.Print and log.Writer: the writer, or the handler of slog.SetDefault
	flagValues                     // flag.Parse: the methods of a flag.Value, and the functions of flag.Func
	randReader                     // a Read of crypto/rand.Reader
	flagOutput                     // flag.Parse with a wrong flag: the writer of (*flag.FlagSet).SetOutput
)

// registrars are the functions that register code.
var registrars = map[string]library{
	"log.SetOutput": logOutput, "(*log.Logger).SetOutput": logOutput, "log/slog.SetDefault": logOutput,
	"log.New": logOutput, "log/slog.NewLogLogger": logOutput, // other code can have the logger
	"flag.Var": flagValues, "flag.Func": flagValues, "flag.BoolFunc": flagValues, "flag.TextVar": flagValues,
	"(*flag.FlagSet).SetOutput": flagOutput,
	"(*flag.FlagSet).Var":       flagValues, "(*flag.FlagSet).Func": flagValues, "(*flag.FlagSet).BoolFunc": flagValues, "(*flag.FlagSet).TextVar": flagValues,
}

// registeredCalls are the methods of the registered values that the library calls.
var registeredCalls = map[library][]string{
	logOutput:  {"Write", "Enabled", "Handle", "WithAttrs", "WithGroup", "XORKeyStream"},
	flagValues: {"Set", "String", "IsBoolFlag", "Get", "MarshalText", "UnmarshalText"},
	flagOutput: {"Write"},
}

// registrarMethods are the methods of registrars with their sigKey: a program can call
// one through an interface of its own.
var registrarMethods = map[string]library{
	"SetOutput io.Writer:": logOutput | flagOutput, "Var flag.Value,string,string:": flagValues,
	"Func string,string,func(string) error:": flagValues, "BoolFunc string,string,func(string) error:": flagValues,
	"TextVar encoding.TextUnmarshaler,string,encoding.TextMarshaler,string:": flagValues,
}

// registrarOf gives the library in which fn registers code, or 0.
func registrarOf(fn *types.Func) library {
	sig := fn.Type().(*types.Signature)
	if sig.Recv() != nil && types.IsInterface(sig.Recv().Type()) {
		return registrarMethods[fn.Name()+" "+sigKey(sig)]
	}
	return registrars[fn.FullName()] | tableRegistrars[fn.FullName()]
}

// libraryOf gives the library of a package with one of the registrars, or with a
// variable that a program can set to code of its own.
func libraryOf(p *types.Package) library {
	if p == nil {
		return 0
	}
	switch p.Path() {
	case "log", "log/slog":
		return logOutput
	case "flag":
		return flagValues | flagOutput
	case "crypto/rand":
		return randReader
	}
	return 0
}

// registered is a place that registers code.
type registered struct {
	lib library
	at  string // what registers it, and where
	use *stateUse
	// open: the value can come from another package, which can have the types and
	// the functions that this one does not see.
	open bool
	// funcs: it can be or hold a function value that go2lean does not know (addFuncs).
	funcs bool
	// shared: other code can have the memory of the value.
	shared bool
	mem    []types.Type // of the memory of other code that it writes
	// std: the value can be one of the standard library that has memory (a
	// *bytes.Buffer), and other code can have it too.
	std bool
	why string // what the code changes, or ""
	// importer: a package that imports this one registers it, and why has all that it changes
	// (registeredby.go).
	importer bool
	// acquires: it can acquire a mutex or an atomic, or wait for another goroutine
	// (translator.acquires).
	acquires bool
}

// runsLibrary gives the libraries whose registered code a use of id can run.
func (t *translator) runsLibrary(id *ast.Ident) library {
	switch o := t.info.Uses[id].(type) {
	case *types.Func:
		if lib := tableRuns(o); lib != 0 {
			return lib
		}
		lib, starts := libraryOf(o.Pkg()), []string{"Print", "Fatal", "Panic", "Output", "Writer", "Debug", "Info", "Warn", "Error", "Log"}
		if lib&flagValues != 0 {
			starts = []string{"Parse", "Set", "PrintDefaults", "Output"}
		}
		if lib == randReader || lib != 0 && registrarOf(o) == 0 && slices.ContainsFunc(starts, func(s string) bool { return strings.HasPrefix(o.Name(), s) }) {
			return lib
		}
	case *types.Var:
		if lib := libraryOf(o.Pkg()); lib&flagValues != 0 && o.Name() == "Usage" {
			return lib // it calls PrintDefaults
		}
		// A variable of the program can have the value of rand.Reader.
		if libraryOf(o.Pkg()) == randReader || isGlobalVar(o) && (o.Pkg() == t.pkg || t.isDep(o.Pkg())) && !isError(o.Type()) && t.holdsInterface(o.Type()) {
			return randReader
		}
	}
	return 0
}

// usesFuncs records in u that the code with the expression e can call a function because it
// has the value of e, itself or by giving it to other code: a function value, or a value
// that has one in it, such as a *sync.Pool. skip has the expressions that the code only
// selects a field or a method of the program from, or compares with nil.
func (t *translator) usesFuncs(u *stateUse, e ast.Expr, skip map[ast.Expr]bool) {
	switch x := e.(type) {
	case *ast.ParenExpr:
		if skip[x] {
			skip[x.X] = true
		}
		return
	case *ast.FuncLit:
		return // bodyState has its body
	case *ast.BinaryExpr:
		if isNil(t.info, x.X) || isNil(t.info, x.Y) {
			skip[x.X], skip[x.Y] = true, true
		}
	case *ast.SelectorExpr:
		if s := t.info.Selections[x]; s != nil && (s.Kind() == types.FieldVal || s.Obj().Pkg() == t.pkg || t.isDep(s.Obj().Pkg())) {
			skip[x.X] = true
		}
	}
	if _, ok := t.info.Uses[identOf(e)].(*types.Func); ok || skip[e] || !t.info.Types[e].IsValue() {
		return
	}
	typesIn(t.typeOf(e), func(ty types.Type) {
		for _, ty := range termsOf(ty) {
			_, ok := ty.Underlying().(*types.Signature)
			u.funcs = u.funcs || ok
		}
	})
}

// libraryGets is what a package can give to code out of the program that keeps it, by the
// types of the names that the package uses.
type libraryGets struct {
	methods map[string]bool // the names of the methods of an interface that such code gets
	given   map[string]bool // those of an interface that such a method gives: the net.Addr of a net.Conn
	called  map[string]bool // those of an interface of such code that the program calls itself
	funcs   bool            // it can set a field that has a function, such as slog.HandlerOptions.ReplaceAttr
}

// findLibraryGets finds the libraryGets of the package. A value with the type io.Writer
// does not show it: the Write of a cipher.StreamWriter runs the Encrypt of a cipher.Block.
func (t *translator) findLibraryGets() *libraryGets {
	g := &libraryGets{methods: map[string]bool{}, given: map[string]bool{}, called: map[string]bool{}}
	outside := func(o types.Object) bool { return o.Pkg() != nil && o.Pkg() != t.pkg && !t.isDep(o.Pkg()) }
	seen := map[types.Type]bool{}
	depth := 0
	var gets func(ty types.Type)
	gets = func(ty types.Type) {
		if u, ok := ty.Underlying().(*types.Interface); ok && depth > 0 {
			for m := range u.Methods() {
				g.given[m.Name()] = true
			}
		}
		if seen[ty] {
			return
		}
		seen[ty] = true
		switch u := ty.Underlying().(type) { // the fields of a struct count where the program sets them
		case *types.Interface:
			for m := range u.Methods() {
				g.methods[m.Name()] = true
				depth++
				gets(m.Type())
				depth--
			}
		case *types.Signature:
			gets(u.Results())
		case *types.Tuple:
			for v := range u.Variables() {
				gets(v.Type())
			}
		case *types.Map:
			gets(u.Key())
			gets(u.Elem())
		case interface{ Elem() types.Type }:
			gets(u.Elem())
		}
	}
	setsVar := func(v *types.Var, in bool) {
		if in && (v.IsField() || types.IsInterface(v.Type())) {
			gets(v.Type())
			if u, ok := v.Type().Underlying().(*types.Interface); ok && v.IsField() && u.NumMethods() == 0 {
				g.methods[anyMethod] = true // tls.Certificate.PrivateKey: the library asserts its type
			}
			// No value of flag or sync is a writer or a handler.
			g.funcs = g.funcs || holdsFuncValue(v.Type()) && v.Pkg().Path() != "flag" && v.Pkg().Path() != "sync"
		}
	}
	for _, o := range t.usesInCode() {
		switch o := o.(type) {
		case *types.Func: // an interface of the program can have a method of the library
			if recv := o.Signature().Recv(); outside(o) || recv != nil && types.IsInterface(recv.Type()) {
				gets(o.Signature().Params())
				if outside(o) && recv != nil && types.IsInterface(recv.Type()) {
					g.called[o.Name()] = true
				}
			}
		case *types.Var:
			setsVar(o, outside(o))
		}
	}
	named := map[ast.Expr]bool{} // the types of the type declarations
	for _, f := range t.files {
		ast.Inspect(f, func(n ast.Node) bool {
			unnamed := false // it sets fields and does not name them
			var ty types.Type
			switch n := n.(type) {
			case *ast.CompositeLit:
				ty = t.typeOf(n)
				if len(n.Elts) > 0 {
					_, keyed := n.Elts[0].(*ast.KeyValueExpr)
					unnamed = !keyed
				}
			case *ast.CallExpr:
				if unnamed = t.info.Types[n.Fun].IsType(); unnamed {
					ty = t.typeOf(n)
					if p, ok := ty.Underlying().(*types.Pointer); ok {
						ty = p.Elem() // (*slog.HandlerOptions)(&cfg{…})
					}
				}
			case *ast.TypeSpec:
				named[ast.Unparen(n.Type)] = true
			case *ast.StructType:
				// A value of a struct with no name can become one of the library with no conversion.
				ty, unnamed = t.typeOf(n), !named[n]
			}
			if unnamed {
				if st, ok := ty.Underlying().(*types.Struct); ok {
					_, noName := types.Unalias(ty).(*types.Struct)
					for v := range st.Fields() {
						setsVar(v, noName || outside(v))
					}
				}
			}
			return true
		})
	}
	return g
}

// programGets joins the libraryGets of the packages of the program.
func (t *translator) programGets() *libraryGets {
	if t.gets == nil {
		t.gets = t.findLibraryGets()
		for _, p := range t.programImports() {
			g := t.depFactsOf(p).gets
			maps.Copy(t.gets.methods, g.methods)
			maps.Copy(t.gets.given, g.given)
			maps.Copy(t.gets.called, g.called)
			t.gets.funcs = t.gets.funcs || g.funcs
		}
	}
	return t.gets
}

// sigKey gives the types of a function, the same in each package.
func sigKey(sig *types.Signature) string {
	key := func(vs *types.Tuple) string {
		var s []string
		for v := range vs.Variables() {
			s = append(s, types.TypeString(v.Type(), nil))
		}
		return strings.Join(s, ",")
	}
	return key(sig.Params()) + ":" + key(sig.Results())
}

// eachLit calls visit for each function literal of the package.
func (t *translator) eachLit(visit func(*ast.FuncLit)) {
	for _, f := range t.files {
		ast.Inspect(f, func(n ast.Node) bool {
			if lit, ok := n.(*ast.FuncLit); ok {
				visit(lit)
			}
			return true
		})
	}
}

// valueNames gives the functions of the package that a use of their name makes a function
// value: each use but a call.
func (t *translator) valueNames() map[*types.Func]bool {
	called := map[*ast.Ident]bool{}
	for _, f := range t.files {
		ast.Inspect(f, func(n ast.Node) bool {
			if c, ok := n.(*ast.CallExpr); ok {
				called[calleeIdent(c)] = true
			}
			return true
		})
	}
	names := map[*types.Func]bool{}
	for id, o := range t.usesInCode() {
		if fn, ok := o.(*types.Func); ok && !called[id] {
			names[fn.Origin()] = true
		}
	}
	return names
}

// registers tells if the package has a place that can register code, on the syntax.
func (t *translator) registers() bool {
	for _, o := range t.usesInCode() {
		switch o := o.(type) {
		case *types.Func:
			if registrarOf(o) != 0 {
				return true
			}
		case *types.Var:
			// flag.Usage = f, rand.Reader = r, *log.Default() = *l
			if o.Pkg() != t.pkg && (isGlobalVar(o) && libraryOf(o.Pkg()) != 0 || tableOf(o) != 0) {
				return true
			}
		}
		if o.Name() == "Default" && o.Pkg() != nil && o.Pkg().Path() == "log" {
			return true
		}
	}
	return false
}

// registeringDeps gives the other packages of the program that can register code,
// themselves or with a function of a package that they import.
func (t *translator) registeringDeps() []*types.Package {
	if t.regDeps == nil {
		can := func(p *types.Package) bool { return t.isDep(p) && t.depFactsOf(p).registers }
		out := []*types.Package{}
		for _, p := range t.programImports() {
			if can(p) || slices.ContainsFunc(t.importsOf(p), can) {
				out = append(out, p)
			}
		}
		t.regDeps = &out
	}
	return *t.regDeps
}

// findRegistered finds the places of the package that register code, before the
// fixed point of findStateUses, which completes their use.
func (t *translator) findRegistered() {
	t.registered = nil
	add := func(b *bodyFlow, lib library, name string, at ast.Node, values []ast.Expr) {
		r := &registered{lib: lib, at: name + " at " + t.filePos(at.Pos()), use: newStateUse()}
		w := &regWalk{t: t, b: b, r: r}
		for table, names := range tableCalls {
			if lib&table != 0 {
				for _, n := range names {
					r.use.dynamic[n] = true
				}
			}
		}
		for _, v := range values {
			w.value(v)
		}
		if values == nil {
			w.unknown(nil)
		}
		t.registered = append(t.registered, r)
	}
	walk := func(b *bodyFlow, root ast.Node) {
		var stack []ast.Node
		ast.Inspect(root, func(n ast.Node) bool {
			if n == nil {
				stack = stack[:len(stack)-1]
				return true
			}
			switch n := n.(type) {
			case *ast.Ident:
				t.registrar(n, stack, func(lib library, name string, values []ast.Expr) { add(b, lib, name, n, values) })
			case *ast.RangeStmt:
				for _, l := range []ast.Expr{n.Key, n.Value} {
					if l == nil || n.Tok != token.ASSIGN {
						continue
					}
					if lib := t.placeLibrary(l); lib != 0 && b.outsidePlace(l) {
						add(b, lib, "an assignment to "+types.ExprString(l), n, nil)
					}
				}
			case *ast.AssignStmt:
				for i, l := range n.Lhs {
					if lib := t.placeLibrary(l); lib != 0 && b != nil && b.outsidePlace(l) {
						r := n.Rhs[0]
						if len(n.Lhs) == len(n.Rhs) {
							r = n.Rhs[i]
						}
						add(b, lib, "an assignment to "+types.ExprString(l), n, []ast.Expr{r})
					}
				}
			}
			stack = append(stack, n)
			return true
		})
	}
	t.eachFunc(func(fd *ast.FuncDecl, _ *types.Func) {
		if fd.Body != nil {
			walk(t.newBodyFlow(fd), fd.Body)
		}
	})
	if fd := t.varCode(); fd != nil {
		walk(t.newBodyFlow(fd), fd.Body)
	}
	for _, f := range t.files {
		for _, d := range f.Decls {
			if g, ok := d.(*ast.GenDecl); ok && g.Tok == token.VAR {
				var stack []ast.Node
				ast.Inspect(g, func(n ast.Node) bool {
					if n == nil {
						stack = stack[:len(stack)-1]
						return true
					}
					if _, ok := n.(*ast.FuncLit); ok {
						return false // varCode has it
					}
					if id, ok := n.(*ast.Ident); ok {
						t.registrar(id, stack, func(lib library, name string, _ []ast.Expr) { add(nil, lib, name, id, nil) })
					}
					stack = append(stack, n)
					return true
				})
			}
		}
	}
	// A function of another package can register a value of this one.
	for _, p := range t.registeringDeps() {
		for _, o := range t.depModelOfPkg(p).registered {
			r := &registered{lib: o.lib, at: o.at, use: newStateUse(), funcs: o.funcs, open: o.open, std: o.std, why: o.why, acquires: o.acquires}
			// The code there can call a method of a value that this package gives it (h.Out = w{}),
			// and write memory that it gives it.
			r.use.addFlags(o.use)
			maps.Copy(r.use.dynamic, o.use.dynamic)
			r.shared = len(o.use.dynamic) > 0
			for _, ty := range o.mem {
				r.mem = append(r.mem, t.here(ty))
			}
			if o.open {
				r.shared = true
				(&regWalk{t: t, r: r}).hidden()
			}
			t.registered = append(t.registered, r)
		}
	}
	for _, r := range t.registered {
		if r.funcs {
			t.addFuncs(r)
		}
	}
}

// here gives the type ty of another package as this one has it, or nil if it does not
// have the type.
func (t *translator) here(ty types.Type) types.Type {
	if p, ok := ty.(*types.Pointer); ok {
		ty = types.Unalias(p.Elem())
	}
	if n, ok := ty.(*types.Named); ok && n.Obj().Pkg() != nil {
		for _, p := range t.programImports() {
			if p.Path() == n.Obj().Pkg().Path() {
				if tn, ok := p.Scope().Lookup(n.Obj().Name()).(*types.TypeName); ok {
					return types.NewPointer(tn.Type())
				}
			}
		}
	}
	return nil
}

// registrar calls add if the use id of a name, in the nodes of stack, registers
// code: with its values if it is a call, and with nil if they are not known.
func (t *translator) registrar(id *ast.Ident, stack []ast.Node, add func(lib library, name string, values []ast.Expr)) {
	i := len(stack) - 1
	var e ast.Expr = id
	up := func() ast.Node {
		for ; i >= 0; i-- {
			switch p := stack[i].(type) {
			case *ast.ParenExpr:
				e = p
				continue
			case *ast.SelectorExpr:
				if p.Sel == id {
					e = p
					continue
				}
			}
			return stack[i]
		}
		return nil
	}
	switch o := t.info.Uses[id].(type) {
	case *types.Func:
		lib := registrarOf(o)
		if lib == 0 {
			return
		}
		if c, ok := up().(*ast.CallExpr); ok && ast.Unparen(c.Fun) == ast.Unparen(e) {
			if t.flagMut.regs[c] != nil {
				return // the model of the Parse of this set has the value
			}
			add(lib, o.FullName(), slices.Concat([]ast.Expr{}, c.Args))
			return
		}
		add(lib, o.FullName(), nil)
	case *types.Var:
		lib := libraryOf(o.Pkg()) | tableOf(o)
		if lib == 0 || o.Pkg() == t.pkg || !isGlobalVar(o) && !(o.IsField() && holdsCode(o.Type())) {
			return
		}
		if p, ok := up().(*ast.UnaryExpr); ok && p.Op == token.AND { // &rand.Reader, &fs.Usage
			add(lib, "the address of "+o.Pkg().Name()+"."+o.Name(), nil)
		}
	}
}

// placeLibrary gives the library whose code can use the place e of an assignment.
func (t *translator) placeLibrary(e ast.Expr) (lib library) {
	ast.Inspect(e, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			if v, ok := t.info.Uses[id].(*types.Var); ok && v.Pkg() != t.pkg {
				lib |= libraryOf(v.Pkg()) | tableOf(v)
			}
		}
		if x, ok := n.(ast.Expr); ok && t.typeOf(x) != nil {
			ty := types.Unalias(t.typeOf(x))
			if p, ok := ty.Underlying().(*types.Pointer); ok {
				ty = types.Unalias(p.Elem())
			}
			if n, ok := ty.(*types.Named); ok && n.Obj().Pkg() != t.pkg {
				lib |= libraryOf(n.Obj().Pkg()) | tableOf(n.Obj())
			}
		}
		return true
	})
	return lib
}

// regWalk finds the code in a registered value.
type regWalk struct {
	t *translator
	b *bodyFlow // the function that registers it, or nil
	r *registered
}

// calls gives the names of the methods that the library can call: its own, and the ones
// that another library value which has the value calls.
func (w *regWalk) calls() map[string]bool {
	names := maps.Clone(w.t.programGets().methods)
	for lib, ns := range registeredCalls {
		if w.r.lib&lib != 0 {
			for _, n := range ns {
				names[n] = true
			}
		}
	}
	return names
}

// hidden adds what a value with an interface type can run.
func (w *regWalk) hidden() {
	maps.Copy(w.r.use.dynamic, w.calls())
	w.r.funcs = w.r.funcs || w.t.programGets().funcs
}

// methods adds the methods of the values in a value of type ty.
func (w *regWalk) methods(ty types.Type) {
	names := w.calls()
	w.t.dynMethods(ty, func(m *types.Func) {
		if canCall(names, m.Name()) {
			w.r.use.calls[m] = true
		}
	})
}

// unknown adds what a value of type ty can be if go2lean knows only its type. ty is
// nil if it does not know the type.
func (w *regWalk) unknown(ty types.Type) {
	w.r.shared = true
	w.r.std = w.r.std || ty == nil || w.t.holdsInterface(ty) || w.t.holdsStdTarget(ty, w.r.lib)
	if ty != nil {
		w.methods(ty)
		typesIn(ty, func(ty types.Type) {
			switch u := ty.Underlying().(type) {
			case *types.Signature:
				w.r.open, w.r.funcs = true, true
			case *types.Interface:
				for m := range u.Methods() {
					w.r.use.dynamic[m.Name()] = true
				}
			}
		})
		if !w.t.holdsInterface(ty) {
			return
		}
	}
	w.r.open = true
	w.hidden()
	w.r.funcs = w.r.funcs || ty == nil && w.r.lib&flagValues != 0
}

// value adds the code in the value e.
func (w *regWalk) value(e ast.Expr) {
	t := w.t
	e = ast.Unparen(e)
	tv := t.info.Types[e]
	if tv.Value != nil || tv.IsNil() || tv.IsType() {
		return
	}
	switch x := e.(type) {
	case *ast.FuncLit:
		w.r.use.addBody(t.bodyState(t.litCode([]*ast.FuncLit{x})))
		w.r.mem = append(w.r.mem, w.b.captured(x)...)
		w.r.acquires = w.r.acquires || t.litAcquires(x)
		ast.Inspect(x.Body, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok {
				if v, ok := t.info.Uses[id].(*types.Var); ok && !v.IsField() && !isGlobalVar(v) && !(x.Pos() <= v.Pos() && v.Pos() < x.End()) && holdsCode(v.Type()) {
					w.unknown(v.Type())
				}
			}
			return true
		})
		return
	case *ast.CompositeLit:
		w.methods(tv.Type)
		for _, el := range x.Elts {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				if _, isStruct := tv.Type.Underlying().(*types.Struct); !isStruct {
					w.value(kv.Key)
				}
				el = kv.Value
			}
			w.value(el)
		}
		return
	case *ast.UnaryExpr:
		if lit, ok := ast.Unparen(x.X).(*ast.CompositeLit); ok && x.Op == token.AND {
			w.methods(tv.Type)
			w.value(lit)
			return
		}
	case *ast.CallExpr:
		if isBuiltinCall(t.info, x, "new") {
			w.methods(tv.Type)
			if !isNewOfType(t.info, x) {
				w.value(x.Args[0])
			}
			return
		}
		if t.info.Types[x.Fun].IsType() {
			w.methods(tv.Type)
			w.value(x.Args[0])
			if isUnsafePointer(t.typeOf(x.Args[0])) {
				w.r.mem = append(w.r.mem, t.typeOf(x.Args[0])) // the memory has another type too
			}
			return
		}
		if fn := t.callee(x); fn != nil && t.isStd(fn) {
			// The library made the result from its arguments: io.MultiWriter(w, v).
			if sel, ok := ast.Unparen(x.Fun).(*ast.SelectorExpr); ok && t.info.Selections[sel] != nil {
				w.value(sel.X)
			}
			for _, a := range x.Args {
				w.value(a)
				if _, ok := t.typeOf(a).Underlying().(*types.Slice); ok {
					w.r.mem = append(w.r.mem, t.typeOf(a)) // bytes.NewBuffer(b)
				}
			}
			if len(w.r.use.calls) > 0 {
				maps.Copy(w.r.use.dynamic, t.programGets().given)
			}
			return
		} else if fn != nil && t.otherModule(fn.Pkg()) {
			// The result can call each method of an argument.
			for _, a := range x.Args {
				w.value(a)
				t.dynMethods(t.typeOf(a), func(m *types.Func) { w.r.use.calls[m] = true })
				if t.holdsInterface(t.typeOf(a)) {
					w.r.use.dynamic[anyMethod] = true
				}
			}
		}
	case *ast.Ident, *ast.SelectorExpr:
		id, ok := x.(*ast.Ident)
		if !ok {
			id = x.(*ast.SelectorExpr).Sel
		}
		switch o := t.info.Uses[id].(type) {
		case *types.Func:
			if t.isStd(o) {
				if o.Signature().Recv() != nil { // csv.NewWriter(w).Flush runs w
					w.r.open, w.r.shared, w.r.funcs = true, true, true
				}
				return
			}
			if recv := o.Type().(*types.Signature).Recv(); recv == nil || !types.IsInterface(recv.Type()) {
				w.r.use.calls[o.Origin()] = true
				w.r.shared = true // the receiver of a method value
				return
			}
		case *types.Var:
			if isGlobalVar(o) && o.Pkg() != t.pkg && !t.isDep(o.Pkg()) && !t.otherModule(o.Pkg()) {
				return // io.Discard
			}
			if _, isIdent := x.(*ast.Ident); isIdent && w.b != nil && !types.IsInterface(o.Type()) && !t.holdsInterface(o.Type()) && !holdsCode(o.Type()) && len(w.b.uses[o]) == 1 && w.b.isFresh(o) {
				w.methods(o.Type())
				return
			}
		}
	}
	w.unknown(tv.Type)
}

// givesOrWrites are the uses of memory after which it can change: a write, or a use that
// gives it to other code.
const givesOrWrites = usedWrite | usedResult | usedHidden | usedKeep | usedLater | usedGiven | opaqueWrite | opaqueResult

// captured finds the memory of variables out of the function literal that it can write.
// Other code can have the variable itself if the function takes its address.
func (b *bodyFlow) captured(lit *ast.FuncLit) (mem []types.Type) {
	addressed := (&funcCtx{t: b.t, fd: b.fd}).addressedVars()
	ast.Inspect(lit.Body, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		v, ok := b.t.info.Uses[id].(*types.Var)
		if !ok || v.IsField() || isGlobalVar(v) || lit.Pos() <= v.Pos() && v.Pos() < lit.End() {
			return true
		}
		if addressed[v] {
			mem = append(mem, types.NewPointer(v.Type()))
		} else if holdsVisible(v.Type()) && (b.isTarget(id) || b.memory(id, flowState{})&givesOrWrites != 0) {
			mem = append(mem, v.Type())
		}
		return true
	})
	return mem
}

// captures tells if a function literal of the package can write memory of a variable out
// of it.
func (t *translator) captures() bool {
	if t.litsWrite == nil {
		found := false
		t.eachLit(func(lit *ast.FuncLit) {
			found = found || t.opts.source || len(t.newBodyFlow(t.litDecl(lit)).captured(lit)) > 0
		})
		t.litsWrite = &found
	}
	return *t.litsWrite
}

// litDecl gives the function that has the literal lit, or varCode.
func (t *translator) litDecl(lit *ast.FuncLit) *ast.FuncDecl {
	decl := t.varCode()
	t.eachFunc(func(fd *ast.FuncDecl, _ *types.Func) {
		if fd.Pos() <= lit.Pos() && lit.End() <= fd.End() {
			decl = fd
		}
	})
	return decl
}

// addFuncs adds to the code of r each function of the program that a function value can
// run. The type of the value does not tell which one: the Scan of a bufio.Scanner runs a
// bufio.SplitFunc, and a function from iter.Pull runs an iter.Seq.
func (t *translator) addFuncs(r *registered) {
	r.funcs = true
	names := t.valueNames()
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		if fd.Recv != nil || names[fn] {
			r.use.calls[fn] = true
		}
	})
	t.eachLit(func(lit *ast.FuncLit) {
		r.use.addBody(t.bodyState(t.litCode([]*ast.FuncLit{lit})))
		r.mem = append(r.mem, t.newBodyFlow(t.litDecl(lit)).captured(lit)...)
		r.acquires = r.acquires || t.litAcquires(lit)
	})
	for _, p := range t.programImports() {
		r.use.vars[p] = true
		r.use.held = r.use.held || t.depFactsOf(p).captures
		r.acquires = r.acquires || t.depFactsOf(p).anyAcquires
	}
}

// visible tells if the translated code can have the memory of a value of type ty, or a
// part of it, or memory that it is a part of, next to a call of lib: in a package-level
// variable, or in an argument. A function that nothing verified uses counts if it runs
// lib, because it has a model too if it translates.
func (t *translator) visible(ty types.Type, lib library) (found bool) {
	written := t.memPlaces(types.NewPointer(ty)).slots
	has := func(ty types.Type) {
		for _, s := range t.memPlaces(types.NewPointer(ty)).slots {
			found = found || !s.outside && slices.ContainsFunc(written, func(w memSlot) bool { return pointsInto(s.ty, w.ty) || pointsInto(w.ty, s.ty) })
		}
	}
	t.eachVisible(lib, func(v *types.Var) {
		has(v.Type())
		if isGlobalVar(v) { // no value has the variable as a part
			found = found || slices.ContainsFunc(written, func(w memSlot) bool { return pointsInto(w.ty, types.NewPointer(v.Type())) })
		}
	})
	return found
}

// eachVisible calls visit for each variable whose memory the translated code can have next
// to a call of lib: see visible.
func (t *translator) eachVisible(lib library, visit func(v *types.Var)) {
	if t.seenBelow != nil {
		for _, v := range *t.seenBelow {
			visit(v)
		}
		return
	}
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		if u := t.stateUses[fn]; !t.scope.skippable(fn) || u != nil && u.runs&lib != 0 {
			for _, p := range allParams(fn.Type().(*types.Signature)) {
				visit(p)
			}
		}
	})
	for _, p := range append(t.programImports(), t.pkg) {
		for _, n := range p.Scope().Names() {
			if v, ok := p.Scope().Lookup(n).(*types.Var); ok {
				visit(v)
			}
		}
	}
}

// holdsStdTarget tells if a value of type ty can hold a value of the standard library with
// memory that a call of lib writes: a bytes.Buffer. A write to an *os.File, which has an
// internal/poll.FD, changes no memory that the program can read.
func (t *translator) holdsStdTarget(ty types.Type, lib library) (found bool) {
	typesIn(ty, func(ty types.Type) {
		n, ok := ty.(*types.Named)
		if !ok || types.IsInterface(n) || n.Obj().Pkg() == nil || n.Obj().Pkg() == t.pkg || t.isDep(n.Obj().Pkg()) || n.Obj().Pkg().Path() == "os" || n.Obj().Pkg().Path() == "internal/poll" {
			return
		}
		for m := range n.Methods() {
			_, ptr := m.Signature().Recv().Type().(*types.Pointer)
			found = found || ptr && (lib&(logOutput|flagOutput) != 0 && m.Name() == "Write" || lib&flagValues != 0 && (m.Name() == "Set" || m.Name() == "UnmarshalText"))
		}
	})
	return found
}

// stdVisible is visible for a value of the standard library. The translated code can have a
// slice of the memory of a bytes.Buffer.
func (t *translator) stdVisible(lib library) (found bool) {
	buffer := false
	for _, o := range t.usesInCode() {
		buffer = buffer || o.Pkg() != nil && o.Pkg().Path() == "bytes" && strings.Contains(o.Name(), "Buffer")
	}
	t.eachVisible(lib, func(v *types.Var) { found = found || t.holdsStdTarget(v.Type(), lib) })
	return found || buffer && lib&(logOutput|flagOutput) != 0 && t.visible(types.NewSlice(types.Typ[types.Byte]), lib)
}

// findRegisteredWhy completes the places that register code, after the fixed point of
// findStateUses.
func (t *translator) findRegisteredWhy() {
	t.findImporterRegistered()
	// The registered code can run a library too: a writer of a log that calls flag.Parse.
	for range t.registered {
		for _, u := range t.stateUses {
			for _, r := range t.registered {
				if r.lib&u.runs != 0 {
					u.runs |= r.use.runs
				}
			}
		}
	}
	for _, r := range t.registered {
		if r.importer {
			continue
		}
		r.acquires = r.acquires || slices.ContainsFunc(t.methodsOf(r.use), t.acquires)
		if r.shared {
			r.mem = append(r.mem, t.writtenReceivers(r.use)...)
		}
		switch {
		case r.why != "":
		case r.lib&randReader != 0:
			r.why = "can panic, and the model of a read of crypto/rand.Reader cannot"
		case r.use.writes() || r.use.held:
			r.why = "changes a package-level variable or the heap"
		case slices.ContainsFunc(r.mem, func(ty types.Type) bool { return ty == nil || t.visible(ty, r.lib) }) || r.std && t.stdVisible(r.lib):
			r.why = "writes memory that other code can have"
		}
	}
}

// writtenReceivers gives the types of the receivers whose memory a method that u calls
// writes, or nil for one that go2lean does not know.
func (t *translator) writtenReceivers(u *stateUse) (out []types.Type) {
	add := func(m *types.Func) {
		if recv := m.Type().(*types.Signature).Recv(); recv != nil && t.paramUse(m, 0)&(usedWrite|opaqueWrite) != 0 {
			out = append(out, recv.Type())
		}
	}
	for m := range u.calls {
		add(m)
	}
	for _, m := range t.allMethods() {
		if canCall(u.dynamic, m.Name()) {
			add(m)
		}
	}
	for _, p := range t.programImports() {
		for key, o := range t.depModelOfPkg(p).stateUses {
			recv, name, ok := strings.Cut(key, ".")
			if !ok || !canCall(u.dynamic, name) || o.recv&(usedWrite|opaqueWrite) == 0 {
				continue
			}
			if tn, ok := p.Scope().Lookup(recv).(*types.TypeName); ok {
				out = append(out, types.NewPointer(tn.Type()))
			} else {
				out = append(out, nil)
			}
		}
	}
	return out
}

// checkRegistered rejects a function that can run registered code that changes
// something that the model has.
func (f *funcCtx) checkRegistered() {
	t := f.t
	u := t.stateUses[t.funcObj(f.fd)]
	if u == nil || u.runs == 0 {
		return
	}
	for _, r := range t.registered {
		if r.lib&u.runs == 0 || r.why == "" {
			continue
		}
		what := "the function " + f.fd.Name.Name + " can run code that the program registers in the standard library, and this code " + r.why
		why := "the model of log.Print, flag.Parse and crypto/rand.Reader runs no code of the program (issue #1399)"
		if r.lib&u.runs&allTables != 0 {
			why = "no contract shows this change (issue #1438)"
		}
		t.unsupportedFix(f.fd, what,
			"the function "+f.fd.Name.Name+" can run code that the program registers in the standard library ("+r.at+"), and this code "+r.why+": "+why,
			"Register code that changes only memory of its own, or do not call the library in this function.")
		return
	}
}
