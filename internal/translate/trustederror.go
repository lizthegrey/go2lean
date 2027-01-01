package translate

import (
	"go/ast"
	"go/types"
	"maps"
	"slices"
	"strings"
)

// writes tells if the function can write the state.
func (u *stateUse) writes() bool {
	return len(u.eff.writes)+len(u.eff.allocs)+len(u.eff.vars)+len(u.deps) > 0
}

// checkTrustedLate rejects a trusted function whose body can run code after
// the function returns that writes the state or the memory of a result
// (issue #906).
func (f *funcCtx) checkTrustedLate() {
	t := f.t
	u := t.trustedState(f.fd)
	if u == nil {
		return
	}
	what := ""
	switch {
	case u.lateResult:
		what = "the //lean:trusted function " + f.fd.Name.Name + " can write memory that it gives away after it returns, in a goroutine or through a value that the library keeps"
	case u.late && u.writes():
		what = "the //lean:trusted function " + f.fd.Name.Name + " can run code after it returns, and uses the state (the package-level variables that change, or the heap)"
	case u.waited && u.recovers:
		what = "the //lean:trusted function " + f.fd.Name.Name + " can panic before it waits for a goroutine that writes, and the program can go on after the panic (recover or //lean:may_panic)"
	default:
		return
	}
	t.unsupportedFix(f.fd, what,
		what+": the model of a call has no effect after its return (issue #906)",
		"Wait for the goroutine: go2lean sees it for a local sync.WaitGroup w, with w.Add(1) before the go statement, defer w.Done() first in the goroutine, and w.Wait() as a statement of the function body.")
}

// errorCalls are the methods of an error that the translated code, or a
// function of the library that it calls, can call.
var errorCalls = []string{"As", "Error", "Format", "GoString", "Is", "Unwrap"}

// checkTrustedMethods rejects a trusted function that can give a value to the
// translated code whose methods the model has no effect for (issue #905): an
// error, or an interface of the standard library. The model of a call of such
// a method uses only the value. So it is an error if the program has a type
// that can be the value, with a method that uses the state, writes its
// receiver or reads an input, or with a Write that writes its argument
// (issue #1396).
func (f *funcCtx) checkTrustedMethods() {
	t := f.t
	t.trustedValues(t.funcObj(f.fd), func(ty types.Type, out bool) {
		walkFlow(ty, out, func(ty types.Type, out bool) bool {
			if !out || !types.IsInterface(ty) || isTypeParam(ty) || !isError(ty) && t.closedSum(ty) {
				return false
			}
			calls := errorCalls
			if !isError(ty) {
				calls = nil
				i := ty.Underlying().(*types.Interface)
				for k := 0; k < i.NumMethods(); k++ {
					calls = append(calls, i.Method(k).Name())
				}
			}
			why := t.unsafeMethod(ty.Underlying().(*types.Interface), calls, false)
			if why == "" {
				return false
			}
			what := "the //lean:trusted function " + f.fd.Name.Name + " can give " + types.TypeString(ty, t.qualifier) + " a value of the program whose method " + why
			reads := "receiver"
			if strings.HasSuffix(why, "its argument") {
				reads = "argument"
			}
			t.unsupportedFix(f.fd, what,
				what+": the model of a call of the method has only its result, as a function of the value (issue #905)",
				"Change the method so that it only reads its "+reads+", or do not give the value back.")
			return true
		})
	})
}

// checkTrustedErrorWrites rejects a trusted function that can write memory behind an
// error in one of its parameters (issues #942 and #1392): e.(*E).n = 7. The model of the
// error is a value, which the caller has after the call too.
func (f *funcCtx) checkTrustedErrorWrites() {
	t := f.t
	fn := t.funcObj(f.fd)
	if !fn.Exported() && !t.namedByTranslated(fn) {
		return // only trusted functions call it, and each has this check
	}
	for i, p := range allParams(fn.Type().(*types.Signature)) {
		if !hasError(p.Type()) || t.paramUse(fn, i)&opaqueWrite == 0 {
			continue
		}
		what := "the //lean:trusted function " + f.fd.Name.Name + " can write the memory of an error in its parameter " + p.Name()
		t.unsupportedFix(f.fd, what,
			what+": the model of an error is a value, so the caller would keep the old one (issue #1392)",
			"Only read the error, or give back a new one.")
	}
}

// writesRecovered tells if the call c is a recover(), and the body can write the memory of its
// value, keep it, or give it back as memory. The body can still read the value, panic with it
// again, also with a part of it or in another error, and give it back as an error.
func (b *bodyFlow) writesRecovered(c *ast.CallExpr) bool {
	const bad = usedWrite | usedAppend | opaqueWrite | usedKeep | usedResult | usedLater | usedGiven
	if !isBuiltinCall(b.t.info, c, "recover") {
		return false
	}
	b.recovered = true
	defer func() { b.recovered = false }()
	return b.memory(c, flowState{shared: true})&bad != 0
}

// checkTrustedRecover rejects a trusted function that can write the memory of a value that it
// recovers, itself or in a function that it calls (issue #1419). Translated code can panic
// with an error that has memory, such as a pointer or a function that gives a slice, and that
// code can still read the memory: the model does not see the write. A panic with memory that
// is not in an error is an error itself (unseenmemory.go).
func (f *funcCtx) checkTrustedRecover() {
	u := f.t.trustedState(f.fd)
	if u == nil || !u.thrown {
		return
	}
	what := "the //lean:trusted function " + f.fd.Name.Name + " can write the memory of a value that it recovers, or keep it or give it back"
	f.t.unsupportedFix(f.fd, what,
		what+": the code that panics can have this memory too, and the model does not see the write (issue #1419)",
		"Only read the value, or copy what you need from it.")
}

// namedByTranslated tells if code other than the body of a trusted function names fn, or if
// fn is a method that an interface of the package can call.
func (t *translator) namedByTranslated(fn *types.Func) (found bool) {
	if fn.Type().(*types.Signature).Recv() != nil && t.interfaceMethod(fn.Name()) {
		return true
	}
	for _, f := range t.files {
		for _, d := range f.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && docHas(fd.Doc, "//lean:trusted") {
				continue
			}
			ast.Inspect(d, func(n ast.Node) bool {
				if id, ok := n.(*ast.Ident); ok {
					o, _ := t.info.Uses[id].(*types.Func)
					found = found || o != nil && o.Origin() == fn.Origin()
				}
				return !found
			})
		}
	}
	return found
}

// hasError tells if a value of type ty can hold an error that the caller knows.
func hasError(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) { found = found || isError(ty) })
	return found
}

// logWriterError rejects the call c, which gives the io.Writer of a logger, if the program
// has one whose Write writes its argument (issue #1396). Code that is not translated can
// put it in a logger: a //lean:trusted function, or an init function.
func (f *funcCtx) logWriterError(c *ast.CallExpr) string {
	t := f.t
	if t.paramUses == nil {
		t.findParamUses()
	}
	why := t.unsafeMethod(t.typeOf(c).Underlying().(*types.Interface), []string{"Write"}, true)
	if why == "" {
		return ""
	}
	what := "the io.Writer of a logger in a program whose method " + why
	return t.unsupportedFix(c, what,
		what+": code that go2lean does not translate can put it in the logger, and the model of w.Write(b) does not write b (issue #1396)",
		"Change the method so that it only reads its argument: the documentation of io.Writer says that it must.")
}

// unsafeMethod gives a method with a name in calls, of a type of the program
// that has the methods of i, that uses the state, writes its receiver, reads
// an input, or is a Write that writes its argument, with the reason. With onlyArg
// it looks only for the last one. It is "" if there is none.
func (t *translator) unsafeMethod(i *types.Interface, calls []string, onlyArg bool) string {
	why := func(name string, u *stateUse, use memUse, args []memUse) string {
		var arg memUse
		for _, a := range args {
			arg |= a
		}
		switch {
		case name == "Write" && arg&(usedWrite|usedAppend) != 0:
			return "can write its argument"
		case arg&usedHidden != 0:
			return "can give the memory of its argument back in an error, a function or an interface"
		case onlyArg:
			return ""
		case u == nil:
			return "has no body"
		case u.uses:
			return "uses the state"
		case use&(usedWrite|opaqueWrite) != 0:
			return "can write its receiver"
		case u.input || use&usedCap != 0:
			return "reads an input"
		}
		return ""
	}
	// The names decide: the receiver can be generic or a pointer.
	has := func(methods map[string]bool) bool {
		for k := 0; k < i.NumMethods(); k++ {
			if !methods[i.Method(k).Name()] {
				return false
			}
		}
		return true
	}
	own := map[types.Object]map[string]bool{}
	fns := t.allMethods()
	for _, m := range fns {
		if n := recvNamed(m.Type().(*types.Signature)); n != nil {
			if own[n.Obj()] == nil {
				own[n.Obj()] = map[string]bool{}
			}
			own[n.Obj()][m.Name()] = true
		}
	}
	for _, m := range fns {
		n := recvNamed(m.Type().(*types.Signature))
		if n == nil || !slices.Contains(calls, m.Name()) || !t.embeds(n) && !has(own[n.Obj()]) {
			continue
		}
		if w := why(m.Name(), t.stateUses[m], t.paramUse(m, 0), t.argUses(m)); w != "" {
			return funcKey(m) + " " + w
		}
	}
	// A type of one package can be embedded in a type of another one.
	embeds := map[string]bool{}
	for obj := range t.embeddedTypes() {
		embeds[typeKey(obj)] = true
	}
	for _, p := range t.programImports() {
		maps.Copy(embeds, t.depModelOfPkg(p).embeds)
	}
	for _, p := range t.programImports() {
		m := t.depModelOfPkg(p)
		methods := map[string]map[string]bool{}
		for key := range m.stateUses {
			if recv, name, ok := strings.Cut(key, "."); ok {
				if methods[recv] == nil {
					methods[recv] = map[string]bool{}
				}
				methods[recv][name] = true
			}
		}
		for _, key := range slices.Sorted(maps.Keys(m.stateUses)) { // the error names the first one
			u := m.stateUses[key]
			recv, name, ok := strings.Cut(key, ".")
			if !ok || !slices.Contains(calls, name) || !embeds[p.Path()+"."+recv] && !has(methods[recv]) {
				continue
			}
			if w := why(name, u, u.recv, u.args); w != "" {
				return p.Name() + "." + key + " " + w
			}
		}
	}
	return ""
}

// embeds tells if the package has a struct with the type n, or a pointer to
// it, in an embedded field, or if n has an embedded field: then a value
// can have methods that the declarations of n do not show.
func (t *translator) embeds(n *types.Named) bool {
	if t.embeddedTypes()[n.Origin().Obj()] {
		return true
	}
	st, ok := n.Underlying().(*types.Struct)
	for i := 0; ok && i < st.NumFields(); i++ {
		if st.Field(i).Embedded() {
			return true
		}
	}
	return false
}

// typeKey is the name of the type obj with the path of its package.
func typeKey(obj types.Object) string {
	if obj.Pkg() == nil {
		return obj.Name()
	}
	return obj.Pkg().Path() + "." + obj.Name()
}

// embeddedTypes gives the types of the embedded fields of the package.
func (t *translator) embeddedTypes() map[types.Object]bool {
	if t.embedFields == nil {
		t.embedFields = map[types.Object]bool{}
		for _, f := range t.files {
			ast.Inspect(f, func(x ast.Node) bool {
				e, ok := x.(*ast.StructType)
				if !ok {
					return true
				}
				st, _ := t.typeOf(e).(*types.Struct)
				for i := 0; st != nil && i < st.NumFields(); i++ {
					if !st.Field(i).Embedded() {
						continue
					}
					ty := types.Unalias(st.Field(i).Type())
					if p, ok := ty.(*types.Pointer); ok {
						ty = types.Unalias(p.Elem())
					}
					if m, ok := ty.(*types.Named); ok {
						t.embedFields[m.Origin().Obj()] = true
					}
				}
				return true
			})
		}
	}
	return t.embedFields
}

// The methods of the program that the library calls, and that keep the memory of an argument, or
// give it back in an error (issues #911 and #978). The documentation of io.Writer and of
// io.Reader says that a method must not keep it, so a program has almost none.

// libraryHooks are the names of the methods with an argument that can hold memory that the library
// calls on a value with an interface, or on one that it finds with a type assertion. The ones of
// the interfaces that the program uses, or calls itself, are in programGets.
var libraryHooks = []string{"Write", "WriteAt", "WriteTo", "Read", "ReadAt", "ReadFrom",
	"UnmarshalJSON", "UnmarshalJSONFrom", "UnmarshalText", "UnmarshalBinary", "UnmarshalXML", "UnmarshalXMLAttr", "GobDecode", "Scan", "Set",
	"AppendText", "AppendBinary", "AppendFormat", "XORKeyStream", "CryptBlocks", "Encrypt", "Decrypt", "Seal", "Open", "Sum", "Sign", "SignMessage",
	"Handle", "WithAttrs", "Push", "RoundTrip", "ServeHTTP", "ScanColumn", "Exec", "ExecContext", "Query", "QueryContext", "Next", "ConvertValue", "CheckNamedValue"}

// hookParam gives for a name of libraryHooks that programs use for methods of their own what the
// first parameter must be, so that the library can call the method: Push of container/heap and
// Set of flag.Value.
var hookParam = map[string]func(types.Type) bool{
	"Push": types.IsInterface,
	"Set":  func(ty types.Type) bool { return isTypeParam(ty) || isString(ty) },
}

// hookCallers has the packages of the standard library, by the start of the path, that call a
// method with the name on a value that they get (issue #1692). io.ReadFull does not run the Scan
// of a type, which is for a database. A name that is not here counts for each package.
var hookCallers = map[string][]string{
	"Scan": {"database/sql", "fmt"}, "ScanColumn": {"database/sql"}, "Next": {"database/sql"},
	"Exec": {"database/sql"}, "ExecContext": {"database/sql"}, "Query": {"database/sql"}, "QueryContext": {"database/sql"},
	"ConvertValue": {"database/sql"}, "CheckNamedValue": {"database/sql"},
	"UnmarshalJSON": {"encoding"}, "UnmarshalJSONFrom": {"encoding"}, "UnmarshalXML": {"encoding"}, "UnmarshalXMLAttr": {"encoding"}, "GobDecode": {"encoding"},
	"UnmarshalText": {"encoding", "flag"}, "UnmarshalBinary": {"encoding", "crypto"},
}

// callsHook tells if a call of fn can run a method of the program with this name. fn is nil for a
// function that is not known. A package that calls a method by a name that it gets, such as
// text/template, can run each one, and so can code of another module.
func callsHook(fn *types.Func, name string) bool {
	callers := hookCallers[name]
	if fn == nil || callers == nil || fn.Name() == name {
		return true
	}
	path := fn.Pkg().Path()
	if !isStdPath(path) || slices.Contains([]string{"reflect", "text/template", "html/template", "net/rpc", "net/rpc/jsonrpc"}, path) {
		return true
	}
	if path == "fmt" && !strings.Contains(fn.Name(), "can") {
		return false // Scan, Fscan, Sscanf, but not Fprintf
	}
	return slices.ContainsFunc(callers, func(p string) bool { return path == p || strings.HasPrefix(path, p+"/") })
}

// argUses gives what the method m can do with each argument.
func (t *translator) argUses(m *types.Func) (out []memUse) {
	for i := range m.Signature().Params().Len() {
		out = append(out, t.paramUse(m, i+1))
	}
	return out
}

// hookMethod is a method that the library can call, with what it can do with one argument.
type hookMethod struct {
	name  string
	param types.Type // or nil if it is not known
	use   func() memUse
}

// hookMethods gives the methods of the program with a name of libraryHooks or of an interface that
// a function of the library gets.
func (t *translator) hookMethods() []hookMethod {
	if t.hooks != nil {
		return *t.hooks
	}
	out := []hookMethod{}
	gets := t.programGets()
	hook := func(name string, ps *types.Tuple) bool {
		if used := gets.methods[name] || gets.called[name] || gets.called[anyMethod]; used || !slices.Contains(libraryHooks, name) {
			return used
		}
		ok := hookParam[name]
		return ok == nil || ps == nil || ps.Len() > 0 && ok(ps.At(0).Type())
	}
	for _, m := range t.allMethods() {
		ps := m.Signature().Params()
		for i := range ps.Len() {
			if hook(m.Name(), ps) {
				out = append(out, hookMethod{funcKey(m), ps.At(i).Type(), func() memUse { return t.paramUse(m, i+1) }})
			}
		}
	}
	for _, p := range t.programImports() {
		// The facts and not the model: depInOut comes here too, and it must not translate p.
		uses := t.depFactsOf(p).argUses
		for _, key := range slices.Sorted(maps.Keys(uses)) {
			recv, name, _ := strings.Cut(key, ".")
			var ps *types.Tuple // nil if it is not known
			if tn, ok := p.Scope().Lookup(recv).(*types.TypeName); ok {
				if m, _, _ := types.LookupFieldOrMethod(types.NewPointer(tn.Type()), true, p, name); m != nil {
					ps = m.Type().(*types.Signature).Params()
				}
			}
			if !hook(name, ps) {
				continue
			}
			for i, use := range uses[key] {
				h := hookMethod{name: p.Name() + "." + key, use: func() memUse { return use }}
				if ps != nil {
					h.param = ps.At(i).Type()
				}
				out = append(out, h)
			}
		}
	}
	t.hooks = &out
	return out
}

// hookFor gives the hookMethods that a call of fn (see callsHook) can run, that can get memory of a
// value of type ty, and for which bad gives true: the first name, and what they do.
func (t *translator) hookFor(fn *types.Func, ty types.Type, bad func(m hookMethod, use memUse) bool) (name string, use memUse) {
	for _, m := range t.hookMethods() {
		if u := m.use(); bad(m, u) && callsHook(fn, m.name[strings.LastIndex(m.name, ".")+1:]) && (m.param == nil || t.canStore(types.NewPointer(m.param), ty, true)) {
			if use |= u; name == "" {
				name = m.name
			}
		}
	}
	return name, use
}

// hookUse gives the use of memory of a value of type ty that the function fn of the library, or a
// function of another package if fn is nil, gives to a method of the program that go2lean does not know: only what the documentation
// of the library forbids. A Read must write its argument, and a Write must not.
func (t *translator) hookUse(fn *types.Func, ty types.Type) memUse {
	_, use := t.hookFor(fn, ty, func(m hookMethod, use memUse) bool {
		return use&(usedKeep|usedLater|usedHidden) != 0 || strings.HasSuffix(m.name, ".Write") && use&(usedWrite|usedAppend) != 0
	})
	return offsetUse(inError(use)) & methodUse
}

// takesHook tells if the function fn of the library gets, in the call c, a value next to the
// argument e that can have a method of the program: an interface parameter, or a value with an
// interface in it.
func (t *translator) takesHook(c *ast.CallExpr, fn *types.Func, e ast.Expr) bool {
	for j, a := range recvArgs(t, c) {
		if a != e && (types.IsInterface(paramType(fn, c, j)) || t.interfaceIn(t.typeOf(a))) {
			return true
		}
	}
	return false
}

// checkHooks rejects a call in translated code that gives memory to a method of the library's
// interfaces, or to a function of the library with a value that has one, if a method of the program
// can give the memory back in an error: the model of the error has no memory (issue #978).
func (f *funcCtx) checkHooks() {
	t := f.t
	if t.paramUses == nil {
		t.findParamUses()
	}
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		fn := t.callee(c)
		if fn == nil || fn.Pkg() == nil || fn.Pkg() == t.pkg || t.isDep(fn.Pkg()) || !hiding(t.typeOf(c), func() bool { return true }) {
			return true
		}
		for _, e := range recvArgs(t, c) {
			if !holdsVisible(t.typeOf(e)) || !t.takesHook(c, fn, e) {
				continue
			}
			if name, _ := t.hookFor(fn, t.typeOf(e), func(_ hookMethod, use memUse) bool { return use&usedHidden != 0 }); name != "" {
				what := "a call of " + fn.Name() + " in a program with the method " + name + ", which can give the memory of its argument back in an error, a function or an interface"
				t.unsupportedFix(c, what,
					what+": the model does not see that the error and "+types.ExprString(e)+" share memory (issue #978)",
					"Give a copy of the argument back.")
				return true
			}
		}
		return true
	})
}
