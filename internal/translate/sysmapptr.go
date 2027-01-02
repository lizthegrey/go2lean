package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
)

// Pointers to structs in a map of a concurrent program (issue #928).
//
// A variable p of the type *T has one local for each field: the address of its
// cell, or the handle of its lock (sysshared.go). An entry of a map[K]*T is one
// value, the list of these locals. So the pointer in the map and the variable
// that it came from have the same cells and the same locks: a write through
// the one is seen through the other, and two goroutines that use the one cell
// through the two are in a race.
//
// The nil pointer is a list with no elements, or the integer 0: each local that
// comes from it is 0. The address 0 is the one of no cell, so a read or a write
// of a field panics at the instruction that does it, as in Go. The handle 0 is
// a real lock, so a use of a lock, and of the address of a field, needs a check
// first (nilCheck). The first cell of the struct shows if the pointer is nil
// (ptrSlot), so T must have one.
//
// Only a map gives a nil pointer: a program with no such map has no checks.

// sysMapPtr says that the values of the map type are pointers to structs that
// the model has.
func sysMapPtr(ty types.Type) bool {
	if ty == nil {
		return false
	}
	m, ok := ty.Underlying().(*types.Map)
	return ok && sysPtr(m.Elem())
}

// sysPtr says that the type is a pointer to a struct with a cell in it.
func sysPtr(ty types.Type) bool {
	if _, ok := types.Unalias(ty).(*types.Pointer); !ok {
		return false
	}
	st := sysStruct(ty)
	if st == nil {
		return false
	}
	_, ok := ptrSlot(st)
	return ok
}

// ptrSlot gives the local, from the first one of a pointer to the struct, that
// has the address of a cell in each struct of the type: that of the first field
// that is an integer, a boolean, a string, a channel or an atomic value. It is
// 0 only for the nil pointer, and two pointers of one type are equal exactly if
// they have the same one.
func ptrSlot(st *types.Struct) (int, bool) {
	// This does not use fieldWidth, which asks if the type of a map is a value:
	// a struct can have a map of pointers to itself.
	var width func(st *types.Struct) int
	inner := func(ty types.Type) *types.Struct {
		if _, ptr := types.Unalias(ty).(*types.Pointer); ptr || sysSync(ty) || sysAtomic(ty) {
			return nil
		}
		return sysStruct(ty)
	}
	width = func(st *types.Struct) int {
		n := 0
		for i := 0; i < st.NumFields(); i++ {
			if in := inner(st.Field(i).Type()); in != nil {
				n += width(in)
			} else {
				n++
			}
		}
		return n
	}
	off := 0
	for i := 0; i < st.NumFields(); i++ {
		ty := types.Unalias(st.Field(i).Type())
		if in := inner(ty); in != nil {
			if k, ok := ptrSlot(in); ok {
				return off + k, true
			}
			off += width(in)
			continue
		}
		if _, ptr := ty.(*types.Pointer); !ptr {
			if _, isChan := ty.Underlying().(*types.Chan); isChan || sysIntBool(ty) || sysIsString(ty) || sysAtomic(ty) {
				return off, true
			}
		}
		off++
	}
	return 0, false
}

// nilSlot is ptrSlot for a pointer that is not in a map: the cell of a field
// with another type, as a slice or a map, shows too if the pointer is nil.
func (sf *sysFunc) nilSlot(st *types.Struct) (int, bool) {
	if k, ok := ptrSlot(st); ok {
		return k, true
	}
	off := 0
	for i := 0; i < st.NumFields(); i++ {
		ty := st.Field(i).Type()
		switch sf.fieldKind(ty) {
		case "cell":
			return off, true
		case "struct":
			if k, ok := sf.nilSlot(sysStruct(ty)); ok {
				return off + k, true
			}
		}
		off += sf.fieldWidth(ty)
	}
	return 0, false
}

// mapPointers says that a function of the program reads a map of pointers, or
// receives from a channel of pointers, so that each pointer to a struct can be
// nil.
func (t *translator) mapPointers(order []*ast.FuncDecl) bool {
	found := false
	chanPtr := func(ch ast.Expr) bool {
		c, ok := t.info.TypeOf(ch).Underlying().(*types.Chan)
		return ok && sysPtr(c.Elem())
	}
	for _, fd := range order {
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.IndexExpr:
				found = found || sysMapPtr(t.info.TypeOf(n.X))
			case *ast.RangeStmt:
				found = found || sysMapPtr(t.info.TypeOf(n.X)) || chanPtr(n.X)
			case *ast.UnaryExpr:
				found = found || n.Op == token.ARROW && chanPtr(n.X)
			}
			return !found
		})
	}
	return found
}

// mapEntry gives the expression m[k] for a map m of pointers, or nil.
func (sf *sysFunc) mapEntry(e ast.Expr) *ast.IndexExpr {
	ix, ok := ast.Unparen(e).(*ast.IndexExpr)
	if !ok {
		return nil
	}
	if tv, ok := sf.t.info.Types[ix.X]; !ok || !sysMapPtr(tv.Type) || !sysVal(tv.Type) {
		return nil
	}
	return ix
}

// entryRoot gives the m[k] of m[k], m[k].f and &m[k].f, or nil.
func (sf *sysFunc) entryRoot(e ast.Expr) *ast.IndexExpr {
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.SelectorExpr:
			if sf.t.info.Selections[x] == nil {
				return nil
			}
			e = x.X
		case *ast.UnaryExpr:
			if x.Op != token.AND {
				return nil
			}
			e = x.X
		default:
			return sf.mapEntry(e)
		}
	}
}

// entryValue reads m[k]: the list of a pointer.
func (sf *sysFunc) entryValue(ix *ast.IndexExpr) string {
	m := sf.expr(ix.X)
	return "(.mapGet " + m + " " + sf.expr(ix.Index) + " (.lit 0))"
}

// unpack gives the locals of a pointer from its value in a map.
func (sf *sysFunc) unpack(base, width int, v string, at ast.Node) {
	tmp := sf.tmp()
	sf.emit(at, fmt.Sprintf(".assign %d %s", tmp, v))
	for k := 0; k < width; k++ {
		sf.emit(at, fmt.Sprintf(".assign %d (.index (.var %d) (.lit %d))", base+k, tmp, k))
	}
	sf.emit(at, fmt.Sprintf(".assign %d (.lit 0)", tmp)) // fewer states
}

// entryTuple reads m[k] into new locals, and gives the first one. The translator
// can look at one expression more than one time, as at a defer and in its call,
// and Go computes the map and the key once: a call in the key has an effect. So
// the first look makes the instructions, and each later one gets their locals.
func (sf *sysFunc) entryTuple(ix *ast.IndexExpr) int {
	if base, ok := sf.entries[ix]; ok {
		return base
	}
	n := sf.width(sf.t.info.TypeOf(ix))
	base := sf.nlocals
	sf.nlocals += n
	sf.unpack(base, n, sf.entryValue(ix), ix)
	if sf.entries == nil {
		sf.entries = map[*ast.IndexExpr]int{}
	}
	sf.entries[ix] = base
	return base
}

// pack gives the value for a map of a pointer to a struct.
func (sf *sysFunc) pack(e ast.Expr, ty types.Type) string {
	e = ast.Unparen(e)
	if sf.t.info.Types[e].IsNil() {
		return "(.lit 0)"
	}
	if ix := sf.mapEntry(e); ix != nil {
		return sf.entryValue(ix)
	}
	n := sf.width(ty)
	base, fresh := 0, false
	lit, isLit := e.(*ast.CompositeLit) // {…} for &T{…}, in a literal of a map
	if u, ok := e.(*ast.UnaryExpr); ok && u.Op == token.AND {
		lit, isLit = ast.Unparen(u.X).(*ast.CompositeLit)
	}
	if c, ok := e.(*ast.CallExpr); ok {
		fresh = isNewOfType(sf.t.info, c)
	}
	if isLit || fresh {
		base = sf.nlocals
		sf.nlocals += n
		sf.allocStruct(base, sysStruct(ty), lit, e)
	} else {
		from, _, ok := sf.tupleOf(e)
		if !ok {
			sf.errorf(e, "this value of a pointer to a struct (only &T{...}, new(T), &c, an entry of a map and another pointer variable)")
			sf.insideExpr(e) // the library calls in it are gaps too
			return "(.lit 0)"
		}
		sf.nilCheck(e)
		base = from
	}
	out := ".nil"
	for k := 0; k < n; k++ {
		out = fmt.Sprintf("(.snoc %s (.var %d))", out, base+k)
	}
	return out
}

// ptrTarget gives the variable l that gets a pointer to a struct from the channel
// ch, or nil: for _, and for a place of one value, as an entry of a map.
func (sf *sysFunc) ptrTarget(ch, l ast.Expr) types.Object {
	id, ok := ast.Unparen(l).(*ast.Ident)
	c, isChan := sf.t.info.TypeOf(ch).Underlying().(*types.Chan)
	if !ok || id.Name == "_" || !isChan || !sysPtr(c.Elem()) {
		return nil
	}
	return sf.obj(id)
}

// recvPtr gives the variable obj the pointer that a receive put in the local v:
// the value of pack, and 0 from a closed channel, which is nil.
func (sf *sysFunc) recvPtr(obj types.Object, v int, at ast.Node) {
	if !sf.flat(obj) {
		sf.errorf(at, "this value of a pointer to a struct in a variable of another type")
		return
	}
	sf.unpack(sf.local(obj), sf.width(obj.Type()), fmt.Sprintf("(.var %d)", v), at)
	sf.emit(at, fmt.Sprintf(".assign %d (.lit 0)", v)) // fewer states
}

// throughPointer gives the pointer that x.f and &x.f go through, or nil: p for
// p, p.f and p.in.f. A pointer in a field is not in the model, so there is one.
func (sf *sysFunc) throughPointer(e ast.Expr) ast.Expr {
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.SelectorExpr:
			if sf.t.info.Selections[x] == nil {
				return nil
			}
			e = x.X
		case *ast.UnaryExpr:
			if x.Op != token.AND {
				return nil
			}
			e = x.X
		case *ast.Ident, *ast.IndexExpr:
			ty := sf.t.info.TypeOf(x)
			if ty == nil || sysStruct(ty) == nil {
				return nil
			}
			if _, ptr := types.Unalias(ty).(*types.Pointer); ptr {
				return x
			}
			return nil
		default:
			return nil
		}
	}
}

// derefs says that Go goes through a pointer that can be nil to compute the
// address or the lock e: p.mu, &p.in and p.in, and not p itself.
func (sf *sysFunc) derefs(e ast.Expr) bool {
	if !sf.t.sysNilPtr {
		return false
	}
	p := sf.throughPointer(e)
	return p != nil && p != ast.Unparen(e)
}

// nilCheck panics if Go goes through a nil pointer to compute the address or the
// lock e. A read and a write of a cell need no check: the address 0 panics.
func (sf *sysFunc) nilCheck(e ast.Expr) {
	if sf.derefs(e) && !sf.noNil {
		sf.nilPanic(sf.throughPointer(e), e)
	}
}

// nilPanic panics if the pointer p is nil.
func (sf *sysFunc) nilPanic(p ast.Expr, at ast.Node) {
	base, st, ok := sf.tupleOf(p)
	if !ok {
		return // the use of the pointer is an error
	}
	k, ok := sf.nilSlot(st)
	if !ok {
		sf.errorf(at, "a pointer to a struct with only locks in it, in a program with a map of pointers (the model does not see if it is nil: add an integer field)")
		return
	}
	sf.check(at, fmt.Sprintf("(.not (.eq (.var %d) (.lit 0)))", base+k))
}

// ptrEq translates x == y for pointers to structs, also with nil. ok is false if
// the model does not have one of the two.
func (sf *sysFunc) ptrEq(x, y ast.Expr) (string, bool) {
	info := sf.t.info
	ty := info.Types[x].Type
	if info.Types[x].IsNil() {
		ty = info.Types[y].Type
	}
	if ty == nil || !sysPtr(ty) || info.Types[x].IsNil() && info.Types[y].IsNil() {
		return "", false
	}
	side := func(e ast.Expr) (string, bool) {
		if info.Types[e].IsNil() {
			return "(.lit 0)", true
		}
		if !types.Identical(info.Types[e].Type, ty) {
			return "", false
		}
		base, st, ok := sf.tupleOf(e)
		if !ok {
			return "", false
		}
		sf.nilCheck(e)
		k, _ := ptrSlot(st)
		return fmt.Sprintf("(.var %d)", base+k), true
	}
	a, ok := side(x)
	if !ok {
		return "", false
	}
	b, ok := side(y)
	return "(.eq " + a + " " + b + ")", ok
}
