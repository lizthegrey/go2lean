package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// What a call leaves as it is (issue #1969).
//
//	c := h.c
//	h.insert() // writes h.c.table, and not h.c
//	return c.table[0]
//
// The call writes its argument h, so each place behind h can have a new value. But
// c is h.c all the time if insert gives no new value to a place that holds a pointer
// of the type of h.c. callAssigns looks at types and not at names, so it does not
// matter how the code gets to the place.

// callAssigns tells if a call of fn can give a new value to a place that a caller has
// and that holds a value of type ty. It is true for code that go2lean does not see, if
// that can get to such a place.
func (t *translator) callAssigns(fn *types.Func, ty types.Type) bool {
	if fn == nil || ty == nil || hasParamIn(ty) {
		return true
	}
	seen := map[*types.Func]bool{}
	var visit func(fn *types.Func) bool
	visit = func(fn *types.Func) bool {
		if fn = fn.Origin(); seen[fn] {
			return false
		}
		seen[fn] = true
		fd := t.declOf(fn)
		trusted := fd != nil && docHas(fd.Doc, "//lean:trusted")
		if fd == nil && (fn.Pkg() == nil || !slices.Contains(quietPackages, fn.Pkg().Path())) {
			return true // its code can have the place from an earlier call
		}
		if fd == nil || fd.Body == nil || trusted {
			sig := fn.Type().(*types.Signature)
			if r := sig.Recv(); r != nil && leadsTo(r.Type(), ty, nil) {
				return true
			}
			for p := range sig.Params().Variables() {
				if leadsTo(p.Type(), ty, nil) {
					return true
				}
			}
		}
		if fd == nil || fd.Body == nil {
			return false
		}
		found := false
		place := func(e ast.Expr) {
			if e == nil {
				return
			}
			if id, ok := ast.Unparen(e).(*ast.Ident); ok {
				v, _ := t.info.ObjectOf(id).(*types.Var)
				if id.Name == "_" || v != nil && !isGlobalVar(v) {
					return // a variable of fn
				}
			}
			found = found || holdsInline(t.typeOf(e), ty)
		}
		elem := func(e ast.Expr) {
			switch u := t.typeOf(e).Underlying().(type) {
			case *types.Slice:
				found = found || holdsInline(u.Elem(), ty)
			case *types.Map:
				found = found || holdsInline(u.Elem(), ty)
			default:
				found = true
			}
		}
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.AssignStmt:
				for _, l := range n.Lhs {
					place(l)
				}
			case *ast.RangeStmt:
				place(n.Key)
				place(n.Value)
				found = found || isFuncType(t.typeOf(n.X)) || hasParamIn(t.typeOf(n.X))
			case *ast.UnaryExpr:
				if n.Op == token.AND {
					place(n.X) // code after the call can write it
				}
			case *ast.GoStmt:
				found = true
			case *ast.CallExpr:
				fun := ast.Unparen(n.Fun)
				switch x := fun.(type) {
				case *ast.IndexExpr:
					fun = x.X
				case *ast.IndexListExpr:
					fun = x.X
				}
				id := identOf(fun)
				if sel, ok := fun.(*ast.SelectorExpr); ok {
					id = sel.Sel
				}
				switch o := t.info.Uses[id].(type) {
				case *types.Func: // see *ast.Ident
				case *types.Builtin:
					switch o.Name() {
					case "append", "clear", "copy", "delete":
						elem(n.Args[0])
					}
				default:
					found = found || !t.info.Types[n.Fun].IsType() // the call of a function value
				}
			case *ast.Ident:
				switch o := t.info.Uses[n].(type) {
				case *types.Func:
					r := o.Type().(*types.Signature).Recv()
					found = found || r != nil && types.IsInterface(r.Type()) || visit(o)
				case *types.PkgName:
					found = found || o.Imported() == types.Unsafe && !trusted
				}
			}
			return !found
		})
		return found
	}
	return visit(fn)
}

// callWritesPast tells if fn writes memory past the struct that an argument points to, as
// in h.c.n = 1 and h.b[i] = 1, and not as in h.n = 1. It looks only at the code of fn and
// the calls in it. It is not for a check: a copy of a slice that lives over such a call is
// one that the checks reject, so rewriteAliases tries to make it the place.
func (t *translator) callWritesPast(fn *types.Func) bool {
	seen := map[*types.Func]bool{}
	var visit func(fn *types.Func) bool
	visit = func(fn *types.Func) bool {
		if fn == nil || seen[fn.Origin()] {
			return false
		}
		seen[fn.Origin()] = true
		fd := t.declOf(fn)
		if fd == nil || fd.Body == nil {
			return false
		}
		past := false
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.AssignStmt:
				for _, l := range n.Lhs {
					past = past || t.levels(l) >= 2
				}
			case *ast.IncDecStmt:
				past = past || t.levels(n.X) >= 2
			case *ast.CallExpr:
				for _, a := range t.inoutArgs(n) {
					level := t.levels(a)
					if !isAddr(a) && isRefType(t.typeOf(a)) {
						level++ // the call writes what a points to
					}
					past = past || level >= 2
				}
				past = past || visit(t.calledFunc(n))
			}
			return !past
		})
		return past
	}
	return visit(fn)
}

// quietPackages are packages of the library that get to the memory of the program only
// through an argument, and that call no code of the program other than an argument.
var quietPackages = []string{"bytes", "cmp", "encoding/binary", "math", "math/bits", "strconv", "strings", "unicode", "unicode/utf8"}

// holdsInline tells if a place of type p has a value of type ty in it, not behind a
// pointer. A conversion of a pointer can change the name of a type. In a generic
// function the type is not known.
func holdsInline(p, ty types.Type) bool {
	if p == nil || hasParamIn(p) || types.Identical(p.Underlying(), ty.Underlying()) {
		return true
	}
	switch u := p.Underlying().(type) {
	case *types.Struct:
		for v := range u.Fields() {
			if holdsInline(v.Type(), ty) {
				return true
			}
		}
	case *types.Array:
		return holdsInline(u.Elem(), ty)
	}
	return false
}

// leadsTo tells if code with a value of type p can write a place behind it that holds
// a value of type ty.
func leadsTo(p, ty types.Type, seen []types.Type) bool {
	if slices.Contains(seen, p) {
		return false
	}
	seen = append(seen, p)
	behind := func(e types.Type) bool { return holdsInline(e, ty) || leadsTo(e, ty, seen) }
	switch u := p.Underlying().(type) {
	case *types.Basic:
		return u.Kind() == types.UnsafePointer
	case *types.Pointer:
		return behind(u.Elem())
	case *types.Slice:
		return behind(u.Elem())
	case *types.Map:
		return behind(u.Elem()) || leadsTo(u.Key(), ty, seen)
	case *types.Array:
		return leadsTo(u.Elem(), ty, seen)
	case *types.Struct:
		for v := range u.Fields() {
			if leadsTo(v.Type(), ty, seen) {
				return true
			}
		}
		return false
	}
	return true // an interface, a function, a channel or a type parameter
}

// hasParamIn tells if ty depends on a type parameter.
func hasParamIn(ty types.Type) bool {
	return mentionsTypeParam(ty, map[types.Type]bool{}) || holdsTypeParam(ty)
}
