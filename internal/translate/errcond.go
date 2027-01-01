package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"path/filepath"
	"slices"
	"strings"
)

// A condition on the Error method of an error type (issue #1630).
//
// The model has the text of an error when it makes the error: Err.val keeps
// what Error() gives, and a call err.Error() reads it, with no condition. So
// the Error method must not panic for any value that the program can have as
// an error. For a type that wraps an error that is not so for each value:
//
//	type W struct{ cause error }
//	func (w *W) Error() string { return w.cause.Error() } // panics for &W{}
//
// A //lean:requires on Error (or Unwrap) says for which values it is. Then
// the model checks it at each place where a value becomes an error, and stops
// there with GoError.pastLen: no contract permits that and nothing recovers it,
// so each proof shows that the value is a good one (toErrIf in Errors.lean).
// Go does not panic there, so go2lean refuses more programs than it must.
//
// That is right only if go2lean sees each such place. Another package that can
// make a value of the type can give it to a function here as an error, with no
// check. So the type must be unexported, no declaration that another package
// can use may give a value of it away, and code of the package that go2lean
// does not prove may only read the fields of a value and call its methods.
// So no method may write the value (errCondMethods).
//
// A proof that a function makes only good values holds under its
// //lean:requires. Code that go2lean does not prove can break them, so it must
// not name such a function (errCondUnproved). A proof also takes for true what no
// line says: a parameter that the function writes shares no memory with another
// one, and a function value gives the same result each time. So such code may
// name a function only if each parameter is a plain value (callerNeeds).

// errCondLines gives the //lean:requires lines of the Error and Unwrap methods
// of tn that say more than that the receiver is not nil.
func (t *translator) errCondLines(tn *types.TypeName) string {
	var out []string
	for _, m := range []string{"Error", "Unwrap"} {
		if fd := t.methodDecl(tn, m); fd != nil {
			if r := errMethodRequires(t, fd); r != "" {
				out = append(out, r)
			}
		}
	}
	return strings.Join(out, " && ")
}

// errCond tells if the values of tn need a check where they become an error.
func (t *translator) errCond(tn *types.TypeName) bool {
	return tn != nil && tn.Pkg() == t.pkg && t.errCondLines(tn) != ""
}

// errCondTypes gives the error types of the package with a condition.
func (t *translator) errCondTypes() map[*types.TypeName]bool {
	if t.errConds == nil {
		t.errConds = map[*types.TypeName]bool{}
		for _, n := range t.pkg.Scope().Names() {
			if tn, ok := t.pkg.Scope().Lookup(n).(*types.TypeName); ok && !tn.IsAlias() && t.errTypeOf(tn.Type()) == tn && t.errCond(tn) {
				t.errConds[tn] = true
			}
		}
	}
	return t.errConds
}

// errCondIn gives the type with a condition that ty is, or that ty is a
// pointer to, or nil.
func (t *translator) errCondIn(ty types.Type) *types.TypeName {
	if ty == nil {
		return nil
	}
	ty = types.Unalias(ty)
	if p, ok := ty.(*types.Pointer); ok {
		ty = types.Unalias(p.Elem())
	}
	if n, ok := ty.(*types.Named); ok && t.errCondTypes()[n.Obj()] {
		return n.Obj()
	}
	return nil
}

// holdsType tells if a value of the type ty can hold, or give, a value of tn:
// also through the methods of an interface and the types in a signature.
func holdsType(ty types.Type, tn *types.TypeName, seen map[types.Type]bool) bool {
	ty = types.Unalias(ty)
	if ty == nil || seen[ty] {
		return false
	}
	seen[ty] = true
	in := func(ty types.Type) bool { return holdsType(ty, tn, seen) }
	switch u := ty.(type) {
	case *types.Named:
		if u.Obj() == tn {
			return true
		}
		for i := 0; i < u.TypeArgs().Len(); i++ {
			if in(u.TypeArgs().At(i)) {
				return true
			}
		}
		for i := 0; i < u.NumMethods(); i++ {
			if in(u.Method(i).Type()) {
				return true
			}
		}
		return in(u.Underlying())
	case *types.Pointer:
		return in(u.Elem())
	case *types.Slice:
		return in(u.Elem())
	case *types.Array:
		return in(u.Elem())
	case *types.Chan:
		return in(u.Elem())
	case *types.Map:
		return in(u.Key()) || in(u.Elem())
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if in(u.Field(i).Type()) {
				return true
			}
		}
	case *types.Tuple:
		for i := 0; i < u.Len(); i++ {
			if in(u.At(i).Type()) {
				return true
			}
		}
	case *types.Signature:
		return in(u.Params()) || in(u.Results())
	case *types.Interface:
		for i := 0; i < u.NumMethods(); i++ {
			if in(u.Method(i).Type()) {
				return true
			}
		}
	case *types.TypeParam:
		return in(u.Constraint())
	case *types.Union:
		for i := 0; i < u.Len(); i++ {
			if in(u.Term(i).Type()) {
				return true
			}
		}
	}
	return false
}

// errCondProblem tells why tn, an error type with a condition, cannot have it,
// or "".
func (t *translator) errCondProblem(tn *types.TypeName) string {
	if why, ok := t.errCondWhy[tn]; ok {
		return why
	}
	if t.errCondWhy == nil {
		t.errCondWhy = map[*types.TypeName]string{}
	}
	why := t.findErrCondProblem(tn)
	t.errCondWhy[tn] = why
	return why
}

func (t *translator) findErrCondProblem(tn *types.TypeName) string {
	if _, ok := tn.Type().Underlying().(*types.Struct); !ok {
		return "it is not a struct"
	}
	if tn.Exported() {
		return "it is exported, so another package can make a value of it, and go2lean checks only the values of this package"
	}
	for st, i := tn.Type().Underlying().(*types.Struct), 0; i < st.NumFields(); i++ {
		if st.Field(i).Exported() {
			return "its field " + st.Field(i).Name() + " is exported, so a function that uses reflect, such as json.Unmarshal, can write it through the error"
		}
	}
	if t.pkg.Name() == "main" {
		// No package can import it.
	} else if why := t.errCondGiven(tn); why != "" {
		return why
	}
	for _, file := range t.files {
		for _, d := range file.Decls {
			if why := t.errCondUse(tn, d); why != "" {
				return why
			}
		}
	}
	if why := t.errCondReads(tn); why != "" {
		return why
	}
	if why := t.errCondMethods(tn); why != "" {
		return why
	}
	if why := t.errCondUnproved(tn); why != "" {
		return why
	}
	return t.errCondStart()
}

// errCondMethods tells which method of tn can write the value that it is called
// on, or can give a pointer to it away, or "". Any code can call a method, also
// through an interface: a write after the value became an error would make the
// condition false, and nothing checks it again. So a method with a pointer
// receiver may only read a field of it, compare it with nil and call a method of
// it, also where go2lean proves the method.
func (t *translator) errCondMethods(tn *types.TypeName) string {
	why := ""
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		recv := fn.Signature().Recv()
		if why != "" || recv == nil || fd.Body == nil || t.errCondIn(recv.Type()) != tn {
			return
		}
		if _, ok := types.Unalias(recv.Type()).(*types.Pointer); !ok {
			return // the method has a copy
		}
		var stack []ast.Node
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			if n == nil {
				stack = stack[:len(stack)-1]
				return true
			}
			if id, ok := n.(*ast.Ident); ok && why == "" && t.info.Uses[id] == recv && !t.readsPointer(id, stack) {
				why = fmt.Sprintf("its method %s can write the value that it is called on, or give a pointer to it away (%s)", fd.Name.Name, t.shortPos(id.Pos()))
			}
			stack = append(stack, n)
			return true
		})
	})
	return why
}

// readsPointer tells if the code around the pointer e, whose path from the root is
// stack, only reads a field of it, calls a method of it or compares it with nil.
func (t *translator) readsPointer(e ast.Expr, stack []ast.Node) bool {
	if len(stack) == 0 {
		return false
	}
	switch p := stack[len(stack)-1].(type) {
	case *ast.SelectorExpr:
		return p.X == e && !t.selectorWrites(p, stack)
	case *ast.BinaryExpr:
		return t.info.Types[p.X].IsNil() || t.info.Types[p.Y].IsNil()
	}
	return false
}

// errCondReads tells which name in the condition of tn is not of the value, or
// "". The condition is checked where the value becomes an error, and it must be
// true when the method runs. So it must not read a variable of the package.
func (t *translator) errCondReads(tn *types.TypeName) string {
	for _, m := range []string{"Error", "Unwrap"} {
		fd := t.methodDecl(tn, m)
		if fd == nil {
			continue
		}
		recv := ""
		if len(fd.Recv.List[0].Names) == 1 {
			recv = fd.Recv.List[0].Names[0].Name
		}
		file := t.pkg.Scope().Innermost(fd.Pos())
		for _, d := range t.directives(fd.Doc) {
			if d.kind != "requires" {
				continue
			}
			for _, at := range identRE.FindAllStringIndex(d.text, -1) {
				name := d.text[at[0]:at[1]]
				if name == recv || strings.HasSuffix(strings.TrimSpace(d.text[:at[0]]), ".") {
					continue
				}
				o := t.pkg.Scope().Lookup(name)
				if o == nil && file != nil {
					_, o = file.LookupParent(name, token.NoPos)
				}
				switch o.(type) {
				case *types.Var, *types.Func, *types.PkgName:
					return "the condition of " + m + " uses " + name + ", and it can say only what the fields of the value are"
				}
			}
		}
	}
	return ""
}

// errCondUnproved tells where code that go2lean does not prove can call a
// function that makes an error of the type tn, or of another with a condition,
// and that needs something from its caller (callerNeeds), or "". The proof of the
// function covers only the calls that give it, and the proof of each caller
// shows that it does.
// A function value can be called by any code.
func (t *translator) errCondUnproved(tn *types.TypeName) string {
	makes := t.taintFrom(t.convertsErrCond, func(types.Object) bool { return false })
	needs := map[types.Object]string{}
	why := ""
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		if !makes[fn] {
			return
		}
		// The library can call it too, such as json.Marshal.
		if n := t.callerNeeds(fd, fn); n != "" && fd.Recv != nil && fd.Name.IsExported() && why == "" {
			why = fmt.Sprintf("the method %s can make one and %s, and code with no proof can call it through an interface (%s)", fd.Name.Name, n, t.shortPos(fd.Pos()))
		}
		if n := t.callerNeeds(fd, fn); n != "" {
			needs[fn] = n
		}
	})
	if why != "" || len(needs) == 0 {
		return why
	}
	for _, file := range t.files {
		for _, d := range file.Decls {
			fd, _ := d.(*ast.FuncDecl)
			var stack []ast.Node
			hidden := 0
			called := map[ast.Node]bool{} // the names of the functions that a checked call calls
			ast.Inspect(d, func(n ast.Node) bool {
				if n == nil {
					if hides(stack[len(stack)-1]) {
						hidden--
					}
					stack = stack[:len(stack)-1]
					return true
				}
				stack = append(stack, n)
				if hides(n) {
					hidden++
				}
				if c, ok := n.(*ast.CallExpr); ok && fd != nil && t.provedFunc(fd) && hidden == 0 {
					fun := ast.Unparen(c.Fun)
					switch x := fun.(type) {
					case *ast.IndexExpr:
						fun = x.X
					case *ast.IndexListExpr:
						fun = x.X
					}
					if id := identOf(fun); id != nil {
						fn, ok := t.info.Uses[id].(*types.Func)
						called[id] = ok && (fn.Signature().Recv() == nil || !types.IsInterface(fn.Signature().Recv().Type()))
					}
				}
				if why != "" || called[n] {
					return true
				}
				for _, u := range t.capUsesIn(n) {
					if needs[u] != "" {
						why = fmt.Sprintf("%s can make one and %s, and code with no proof, or a function value, can call it (%s)", u.Name(), needs[u], t.shortPos(n.Pos()))
					}
				}
				return true
			})
		}
	}
	return why
}

// callerNeeds tells what the proof of fn needs from a caller, or "": a
// //lean:requires, or a parameter that is not a plain value. The receiver can
// also be a pointer to a plain value that fn does not write. A write needs more:
// another parameter, or a field of the receiver, can be an error that holds the
// same pointer.
func (t *translator) callerNeeds(fd *ast.FuncDecl, fn *types.Func) string {
	if docHas(fd.Doc, "//lean:requires") {
		return "has a //lean:requires"
	}
	for i, p := range allParams(fn.Signature()) {
		ty := p.Type()
		if p != fn.Signature().Recv() {
			if !plainValue(ty) {
				return "has the parameter " + p.Name() + ", which can hold memory or a function of the caller"
			}
			continue
		}
		if ptr, ok := types.Unalias(ty).(*types.Pointer); ok {
			if t.inout == nil || slices.Contains(t.inout[fn], i) {
				return "writes its receiver, which another error can hold"
			}
			ty = ptr.Elem()
		}
		if !plainValue(ty) {
			return "has a receiver that can hold memory or a function of the caller"
		}
	}
	return ""
}

// plainValue tells if a value of the type ty holds no memory that other code can
// write, and no code of the caller but the methods of an error.
func plainValue(ty types.Type) bool {
	if isError(ty) {
		return true
	}
	if _, ok := types.Unalias(ty).(*types.TypeParam); ok {
		return false
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return u.Kind() != types.UnsafePointer
	case *types.Array:
		return plainValue(u.Elem())
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if !plainValue(u.Field(i).Type()) {
				return false
			}
		}
		return true
	}
	return false
}

// provedFunc tells if go2lean proves the body of fd.
func (t *translator) provedFunc(fd *ast.FuncDecl) bool {
	return !docHas(fd.Doc, "//lean:trusted") && (t.scope.strict || t.scope.reach[t.funcObj(fd)])
}

// convertsErrCond tells if the code n uses a value of a type with a condition
// other than to read a field, to call a method or to compare it with nil: only
// such a use can turn the value into an error.
func (t *translator) convertsErrCond(n ast.Node) (found bool) {
	if len(t.errCondTypes()) == 0 {
		return false
	}
	plain := map[ast.Expr]bool{}
	ast.Inspect(n, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.SelectorExpr:
			plain[n.X] = true
		case *ast.BinaryExpr:
			if t.info.Types[n.X].IsNil() || t.info.Types[n.Y].IsNil() {
				plain[n.X], plain[n.Y] = true, true
			}
		}
		if e, ok := n.(ast.Expr); ok && !found && !plain[e] {
			tv, ok := t.info.Types[e]
			found = ok && tv.IsValue() && t.errCondIn(tv.Type) != nil
		}
		return !found
	})
	return found
}

// errCondStart tells which code that runs when the package starts can make an
// error of a type with a condition, or "". No proof covers that code: if the
// model of it fails, its variables have an unknown value (init.go), and the
// proofs would read the text of an error that has none.
func (t *translator) errCondStart() string {
	makes := t.taintFrom(t.makesErrCond, func(types.Object) bool { return false })
	is := func(o types.Object) bool { return makes[o] }
	for _, file := range t.files {
		for _, d := range file.Decls {
			switch d := d.(type) {
			case *ast.GenDecl:
				if d.Tok == token.VAR && (t.makesErrCond(d) || t.usesOne(d, is)) {
					return fmt.Sprintf("the value of a package-level variable can make one (%s)", t.shortPos(d.Pos()))
				}
			case *ast.FuncDecl:
				if d.Recv == nil && d.Name.Name == "init" && (t.makesErrCond(d) || t.usesOne(d, is)) {
					return fmt.Sprintf("an init function can make one (%s)", t.shortPos(d.Pos()))
				}
			}
		}
	}
	return ""
}

// errCondGiven tells which declaration of the package can give a value of tn
// to another package, or "". It does not ask if a name is exported where a
// value can carry it: a method of an unexported type, or a field of one.
func (t *translator) errCondGiven(tn *types.TypeName) string {
	holds := func(ty types.Type) bool { return holdsType(ty, tn, map[types.Type]bool{}) }
	for _, n := range t.pkg.Scope().Names() {
		switch o := t.pkg.Scope().Lookup(n).(type) {
		case *types.Var:
			if holds(o.Type()) {
				return "the variable " + n + " holds a value of it, which another package or code with no proof can use"
			}
		case *types.Func:
			if o.Exported() && holds(o.Type()) {
				return "the function " + n + " has it in its type"
			}
		case *types.TypeName:
			if o == tn {
				named := tn.Type().(*types.Named)
				for i := 0; i < named.NumMethods(); i++ {
					sig := named.Method(i).Type().(*types.Signature)
					for _, tup := range []*types.Tuple{sig.Params(), sig.Results()} {
						if holds(tup) {
							return "its method " + named.Method(i).Name() + " has it in its type"
						}
					}
				}
				st := tn.Type().Underlying().(*types.Struct)
				for i := 0; i < st.NumFields(); i++ {
					if holds(st.Field(i).Type()) {
						return "its field " + st.Field(i).Name() + " holds a value of it"
					}
				}
				continue
			}
			if holds(o.Type()) {
				return "the type " + n + " holds a value of it"
			}
		}
	}
	return ""
}

// errCondUse tells which use of a value of tn in the declaration d go2lean
// cannot check, or "".
func (t *translator) errCondUse(tn *types.TypeName, d ast.Decl) string {
	fd, isFunc := d.(*ast.FuncDecl)
	proved := isFunc && fd.Body != nil && t.provedFunc(fd)
	at := func(n ast.Node, what string) string {
		p := t.fset.Position(n.Pos())
		return fmt.Sprintf("%s (%s:%d)", what, filepath.Base(p.Filename), p.Line)
	}
	why := ""
	var stack []ast.Node
	hidden := 0 // the function literals, go and defer statements around the node
	ast.Inspect(d, func(n ast.Node) bool {
		if n == nil {
			top := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			if hides(top) {
				hidden--
			}
			return true
		}
		var parent ast.Node
		if len(stack) > 0 {
			parent = stack[len(stack)-1]
		}
		if why != "" {
			return false
		}
		if e, ok := n.(ast.Expr); ok {
			why = t.errCondExpr(tn, e, parent, stack, proved && hidden == 0, at)
		}
		if why != "" {
			return false
		}
		stack = append(stack, n)
		if hides(n) {
			hidden++
		}
		return true
	})
	return why
}

// hides tells if the model can lose the error of the code in n.
func hides(n ast.Node) bool {
	switch n.(type) {
	case *ast.FuncLit, *ast.GoStmt, *ast.DeferStmt:
		return true
	}
	return false
}

// errCondExpr is errCondUse for one expression. checked tells if a proof covers
// the code.
func (t *translator) errCondExpr(tn *types.TypeName, e ast.Expr, parent ast.Node, stack []ast.Node, checked bool, at func(ast.Node, string) string) string {
	if id, ok := e.(*ast.Ident); ok {
		if inst, ok := t.info.Instances[id]; ok {
			for i := 0; i < inst.TypeArgs.Len(); i++ {
				if holdsType(inst.TypeArgs.At(i), tn, map[types.Type]bool{}) {
					return at(e, "a value of a type parameter can be a value of it")
				}
			}
		}
	}
	tv, ok := t.info.Types[e]
	if !ok || tv.Type == nil || !tv.IsValue() && !tv.HasOk() {
		if tv.IsType() && t.errCondIn(tv.Type) == tn && !checked {
			if c, ok := parent.(*ast.CompositeLit); ok && c.Type == e {
				return at(e, "code with no proof makes a value of it")
			}
			if c, ok := parent.(*ast.CallExpr); ok {
				return at(c, "code with no proof makes a value of it")
			}
		}
		return ""
	}
	if _, ok := tv.Type.(*types.Signature); ok {
		return "" // a function of the package, or a method: its body is checked
	}
	if t.errCondIn(tv.Type) != tn {
		if holdsType(tv.Type, tn, map[types.Type]bool{}) {
			if u, ok := e.(*ast.UnaryExpr); ok && u.Op == token.AND && isErrorsAsTarget(t.info, u, parent) {
				return ""
			}
			// v, ok := err.(*T): the model gives the value that became an
			// error, and the uses of v are checked. It makes no error.
			if _, ok := e.(*ast.TypeAssertExpr); ok && checked && t.assertsTo(tv.Type) == tn {
				return ""
			}
			return at(e, "an expression of type "+types.TypeString(tv.Type, t.qualifier)+" holds a value of it")
		}
		return ""
	}
	if s, ok := parent.(*ast.SelectorExpr); ok && s.X == e {
		if checked || !t.selectorWrites(s, stack) {
			return ""
		}
		return at(e, "code with no proof can write a field of it")
	}
	if !checked {
		return at(e, "code with no proof, or a function literal, a go or a defer statement, uses a value of it other than to read a field or to call a method")
	}
	if c, ok := parent.(*ast.CallExpr); ok && c.Fun != e {
		if tv := t.info.Types[c.Fun]; tv.IsType() {
			return "" // a conversion: valueAs checks it
		}
		fn := t.callee(c)
		if fn == nil || fn.Pkg() != t.pkg {
			if u, ok := e.(*ast.UnaryExpr); ok && u.Op == token.AND && isErrorsAsTarget(t.info, u, parent) {
				return ""
			}
			return at(e, "a call of a function that is not of the package, or of a function value, gets a value of it")
		}
		if fn.Signature().Recv() != nil && types.IsInterface(fn.Signature().Recv().Type()) {
			return at(e, "a call through an interface gets a value of it")
		}
	}
	return ""
}

// assertsTo gives the type with a condition that the first value of the type of
// an assertion v, ok := err.(T) is, or is a pointer to, or nil.
func (t *translator) assertsTo(ty types.Type) *types.TypeName {
	if tup, ok := ty.(*types.Tuple); ok && tup.Len() == 2 {
		return t.errCondIn(tup.At(0).Type())
	}
	return nil
}

// selectorWrites tells if the statement around s, whose path from the root is
// stack, can write the field s, or take its address: also with a slice of an
// array, or a call of a method with a pointer receiver.
func (t *translator) selectorWrites(s *ast.SelectorExpr, stack []ast.Node) bool {
	if sel := t.info.Selections[s]; sel != nil && sel.Kind() != types.FieldVal {
		// A method of the type, whose body is checked by itself. A method
		// value keeps the receiver.
		if len(stack) < 2 {
			return true
		}
		c, ok := stack[len(stack)-2].(*ast.CallExpr)
		return !ok || c.Fun != s
	}
	var n ast.Node = s
	for i := len(stack) - 2; i >= 0; i-- {
		switch p := stack[i].(type) {
		case *ast.SelectorExpr:
			if sel := t.info.Selections[p]; sel != nil && sel.Kind() != types.FieldVal {
				// Go takes the address of the field for such a method, but
				// not if the field is a pointer itself: then the method
				// gets a copy of the field.
				recv := sel.Obj().(*types.Func).Signature().Recv()
				x, ok := n.(ast.Expr)
				return isPointerType(recv.Type()) && (!ok || !isPointerType(t.typeOf(x)))
			}
			n = p
			continue
		case *ast.SliceExpr:
			return p.X == n
		case *ast.ParenExpr, *ast.IndexExpr, *ast.StarExpr:
			n = p
			continue
		case *ast.AssignStmt:
			for _, l := range p.Lhs {
				if l == n {
					return true
				}
			}
		case *ast.IncDecStmt:
			return p.X == n
		case *ast.UnaryExpr:
			return p.Op == token.AND
		case *ast.RangeStmt:
			return p.Key == n || p.Value == n
		}
		return false
	}
	return false
}

// isErrorsAsTarget tells if u is the target of a call of errors.As.
func isErrorsAsTarget(info *types.Info, u *ast.UnaryExpr, parent ast.Node) bool {
	c, ok := parent.(*ast.CallExpr)
	if !ok || len(c.Args) != 2 || c.Args[1] != ast.Expr(u) {
		return false
	}
	s, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return false
	}
	fn, ok := info.Uses[s.Sel].(*types.Func)
	return ok && fn.FullName() == "errors.As"
}

// errPre is the precondition of a method, for errType_ok: its Lean text, and the
// names of the parameters in it.
type errPre struct {
	Params []string
	Pre    string
}

// makesErrCond tells if the code n can turn a value of a type with a condition
// into an error, where the model can stop (toErrIf). It says so for each use of a
// value of the type, which is more than it must.
func (t *translator) makesErrCond(n ast.Node) (found bool) {
	if len(t.errCondTypes()) == 0 {
		return false
	}
	ast.Inspect(n, func(n ast.Node) bool {
		if e, ok := n.(ast.Expr); ok && !found {
			tv, ok := t.info.Types[e]
			found = ok && tv.IsValue() && t.errCondIn(tv.Type) != nil
		}
		return !found
	})
	return found
}
