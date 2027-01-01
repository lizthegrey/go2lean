package translate

import (
	"go/ast"
	"go/types"
	"slices"
)

// The body of an HTTP request (issue #1544). net/http can read and close it after the function that
// sent the request returned: "RoundTrip … may do so in a separate goroutine". That is a write if the
// body is a reader that the caller can see too, or if it has a Read method of the program. A body that
// the function makes itself of its own bytes (bytes.NewReader(b)) is no problem.

// sendsBody has the functions of the library that take the body of a request, or a request.
var sendsBody = []string{"net/http.NewRequest", "net/http.NewRequestWithContext", "net/http.Post", "net/http.Client.Post", "net/http.Client.Do",
	"net/http.Transport.RoundTrip", "net/http.RoundTripper.RoundTrip", "net/http/httputil.ReverseProxy.ServeHTTP",
	"net/http.Handler.ServeHTTP", "net/http.ServeMux.ServeHTTP"} // a ReverseProxy can be behind these

// runsLate is runsLater for a call in the body: a function that sends a request counts if the body can
// reach a reader that it did not make itself.
func (b *bodyFlow) runsLate(fn *types.Func) bool {
	if b.t.runsLater(fn) {
		return true
	}
	if fn == nil || !isSender(fn) && !(b.t.ofProgram(fn.Pkg()) && slices.ContainsFunc(allParams(fn.Type().(*types.Signature)), func(p *types.Var) bool { return isRequest(p.Type()) })) {
		return false // a function of the program that gets a request can send it
	}
	return b.reachesReader()
}

// isSender tells if fn is in sendsBody.
func isSender(fn *types.Func) bool {
	return fn.Pkg() != nil && slices.Contains(sendsBody, fn.Pkg().Path()+"."+funcKey(fn))
}

// senderMethods gives the methods of the program that a function of sendsBody can call: those of a body,
// a transport, a cookie jar and a context.
func (t *translator) senderMethods() (out []*types.Func) {
	for _, name := range []string{"Read", "Close", "WriteTo", "RoundTrip", "Cookies", "SetCookies", "Done", "Err", "Value", "Deadline"} {
		out = append(out, t.namedMethods(name)...)
	}
	return out
}

// hidesReader tells if a parameter p of the function fn of the program can have a value in an interface
// whose use the summary of fn does not show: an interface of the library, or, in another package or in
// a slice, a struct and the like, each interface. A request is such a value too.
func (t *translator) hidesReader(fn *types.Func, p types.Type) (hides bool) {
	if isRequest(p) {
		return true
	}
	typesIn(p, func(ty types.Type) {
		path, _, _ := sysNamed(ty)
		if types.IsInterface(ty) && !isError(ty) && path != "context" {
			hides = hides || ty != types.Unalias(p) || fn.Pkg() != t.pkg || path != "" && isStdPath(path)
		}
	})
	return hides
}

// runsHidden tells if the function fn of the program can use a value after it returns that hidesReader
// does not show: it has late code, or it can put the value where later code of the body b finds it
// (dep.New(r).Start()).
func (b *bodyFlow) runsHidden(fn *types.Func) bool {
	t := b.t
	if t.isLate(fn) || b.runsLate(fn) || len(b.late) > 0 {
		return true
	}
	found := false
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			found = found || slices.ContainsFunc(t.funcsOf(id), t.isLate)
		}
		return !found
	})
	return found
}

func isRequest(ty types.Type) bool {
	path, name, _ := sysNamed(ty)
	return path == "net/http" && name == "Request"
}

// reachesReader tells if a value in the body can have a reader of the caller, of a package-level
// variable or of a type of the program.
func (b *bodyFlow) reachesReader() bool {
	const yes, no = 1, 2
	if b.readers == 0 {
		b.readers = no
		if b.t.hasReader(b.fd, allParams(b.t.funcObj(b.fd).Type().(*types.Signature)), b.t.givesReader) {
			b.readers = yes
		}
	}
	return b.readers == yes
}

// givesReader is reachesReader for a call of the function fn of the program: its result can have such
// a reader, other than one that the call gives to fn.
func (t *translator) givesReader(fn *types.Func) bool {
	fn = fn.Origin()
	if fn.Pkg() != t.pkg {
		gives, known := t.depFactsOf(fn.Pkg()).givesReader[funcKey(fn)]
		return gives || !known
	}
	if t.readerGivers == nil {
		t.readerGivers = map[*types.Func]bool{}
		for changed := true; changed; {
			changed = false
			t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
				if !t.readerGivers[fn] && (fd.Body == nil || t.hasReader(fd, nil, t.givesReader)) {
					t.readerGivers[fn], changed = true, true
				}
			})
		}
	}
	return t.readerGivers[fn]
}

// hasReader tells if a value in the body of fd can have a reader of a type of the program, of one of
// the parameters params, of a package-level variable, or of a call of a function that gives one.
func (t *translator) hasReader(fd *ast.FuncDecl, params []*types.Var, gives func(*types.Func) bool) (found bool) {
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		e, ok := n.(ast.Expr)
		if !ok || found || t.info.Types[e].IsType() {
			return !found
		}
		outside := false
		switch x := e.(type) {
		case *ast.Ident:
			v, ok := t.info.Uses[x].(*types.Var)
			outside = ok && (isGlobalVar(v) && t.ofProgram(v.Pkg()) || slices.Contains(params, v))
		case *ast.CallExpr:
			tv, fn := t.info.Types[x.Fun], t.callee(x)
			switch {
			case tv.IsBuiltin() || tv.IsType() || fn != nil && !t.ofProgram(fn.Pkg()):
			case fn == nil || types.IsInterface(typeOfRecv(fn)):
				outside = true
			default:
				outside = gives(fn)
			}
			if outside && t.holdsRequest(t.typeOf(e)) {
				found = true
			}
		}
		found = found || t.holdsReader(t.typeOf(e), outside)
		return true
	})
	return found
}

func (t *translator) holdsRequest(ty types.Type) (holds bool) {
	typesIn(ty, func(ty types.Type) { holds = holds || isRequest(ty) })
	return holds
}

// holdsReader tells if a value of the type can have a reader with a Read method of the program in it.
// With outside the value comes from other code: then a reader of the library counts too, and an
// interface can have each type.
func (t *translator) holdsReader(ty types.Type, outside bool) bool {
	if ty == nil {
		return false
	}
	seen := map[types.Type]bool{}
	var holds func(ty types.Type) bool
	holds = func(ty types.Type) bool {
		ty = types.Unalias(ty)
		if seen[ty] || isError(ty) {
			return false
		}
		seen[ty] = true
		if path, _, ptr := sysNamed(ty); !ptr && path == "context" {
			return false
		} else if !ptr && path == "net/http" {
			return false // what the body of a request is made of counts, where the program makes it
		}
		if n, ok := ty.(*types.Named); ok && !types.IsInterface(ty) {
			o, _, _ := types.LookupFieldOrMethod(types.NewPointer(ty), true, t.pkg, "Read")
			m, ok := o.(*types.Func)
			// A type of the program with the Read of a field can have a Close of its own.
			if ok && (outside || t.ofProgram(m.Pkg()) || t.ofProgram(n.Obj().Pkg())) {
				return true
			}
			if !t.ofProgram(n.Obj().Pkg()) {
				return false
			}
		}
		switch u := ty.Underlying().(type) {
		case *types.Interface, *types.TypeParam:
			return outside
		case *types.Pointer:
			return holds(u.Elem())
		case *types.Slice:
			return holds(u.Elem())
		case *types.Array:
			return holds(u.Elem())
		case *types.Chan:
			return holds(u.Elem())
		case *types.Map:
			return holds(u.Key()) || holds(u.Elem())
		case *types.Signature:
			return outside && holds(u.Results())
		case *types.Tuple:
			for v := range u.Variables() {
				if holds(v.Type()) {
					return true
				}
			}
		case *types.Struct:
			for f := range u.Fields() {
				if holds(f.Type()) {
					return true
				}
			}
		}
		return false
	}
	return holds(ty)
}

// namesLate tells if the body has a function of the library that runs code later as a value
// (f := time.AfterFunc). go2lean does not follow it: each call can be a call of it.
func (b *bodyFlow) namesLate() bool {
	const yes, no = 1, 2
	if b.lateNames == 0 {
		b.lateNames = no
		ast.Inspect(b.fd.Body, func(n ast.Node) bool {
			id, ok := n.(*ast.Ident)
			if !ok {
				return true
			}
			fn, ok := b.t.info.Uses[id].(*types.Func)
			if !ok || b.t.ofProgram(fn.Pkg()) || !b.runsLate(fn) {
				return true
			}
			var e ast.Node = id
			if sel, ok := b.parent[id].(*ast.SelectorExpr); ok && sel.Sel == id {
				e = sel
			}
			for {
				p, ok := b.parent[e].(*ast.ParenExpr)
				if !ok {
					break
				}
				e = p
			}
			if c, ok := b.parent[e].(*ast.CallExpr); !ok || c.Fun != e {
				b.lateNames = yes
			}
			return true
		})
	}
	return b.lateNames == yes
}
