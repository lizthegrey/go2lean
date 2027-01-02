package translate

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
)

// The layout of memory that a //lean:trusted function sees with two types (issue #910).
//
// A function makes a pointer from a number too when it writes the number over a pointer, or
// reads a pointer where the memory has a number. Both need a conversion of an unsafe.Pointer.
// So a conversion compares the words of the two types: what is a pointer in one must be a
// pointer in the other, to memory that agrees in the same way.
//
// An offset stays inside the memory that the pointer came from (issue #1325), where the type
// repeats, as in a slice. A product i*n that overflows is taken as a multiple of n.

// view tells what code can do with memory that it sees with another type.
type view int

const (
	viewSame view = iota // each pointer is a pointer in both
	viewRead             // a write can put a number, or another pointer, over a pointer
	viewBad              // a read can give a pointer that is a number
)

// memPlace is memory of type ty, from the byte off. With a mod, it is from each byte off + i*mod.
// The type is nil if go2lean does not know it.
type memPlace struct {
	ty       types.Type
	off, mod int64
}

// maxPlaces is how many offsets go2lean looks at. With more, it takes the memory as unknown.
const maxPlaces = 1024

var layoutSizes = types.SizesFor("gc", "amd64")

// viewOf tells what code can do that sees the memory m as a value of type to.
func viewOf(m memPlace, to types.Type) view { return viewIn(m, to, map[[2]types.Type]bool{}) }

func viewIn(m memPlace, to types.Type, seen map[[2]types.Type]bool) view {
	pointers := hasPointers(to)
	unknown := viewRead
	if pointers {
		unknown = viewBad
	}
	if m.ty == nil {
		return unknown
	}
	if m.off == 0 && m.mod == 0 && types.Identical(m.ty, to) {
		return viewSame
	}
	if sizeUnknown(m.ty) || sizeUnknown(to) {
		return unknown
	}
	if !hasPointers(m.ty) {
		if pointers {
			return viewBad
		}
		return viewSame
	}
	for {
		a, ok := m.ty.Underlying().(*types.Array)
		if !ok {
			break
		}
		m.ty = a.Elem()
	}
	size, limit := layoutSizes.Sizeof(m.ty), layoutSizes.Sizeof(to)
	if a, ok := to.Underlying().(*types.Array); ok && limit != 0 {
		// The words of an array repeat.
		n := layoutSizes.Sizeof(a.Elem())
		if all := size / gcd(size, n) * n; limit < 0 || limit > all {
			limit = all
		}
	}
	step := size
	if m.mod != 0 {
		step = gcd(size, m.mod)
	}
	if size/step*(limit/8+1) > 64*maxPlaces {
		return unknown
	}
	out := viewSame
	for off := (m.off%step + step) % step; m.mod != 0 && off < size; off += step {
		out = max(out, viewAt(m.ty, off, size, to, limit, seen))
	}
	if m.mod == 0 {
		out = viewAt(m.ty, (m.off%size+size)%size, size, to, limit, seen)
	}
	return out
}

// viewAt is viewIn for one offset in a type that has pointers.
func viewAt(from types.Type, off, size int64, to types.Type, limit int64, seen map[[2]types.Type]bool) view {
	if off%8 != 0 && hasPointers(to) {
		return viewBad
	}
	out := viewSame
	for w := off &^ 7; w < off+limit; w += 8 {
		var r types.Type
		if off%8 == 0 {
			r = pointerAt(to, w-off)
		}
		out = max(out, viewWord(pointerAt(from, w%size), r, seen))
	}
	return out
}

// viewWord is viewIn for one word: from and to are the types that have a pointer there, or nil.
func viewWord(from, to types.Type, seen map[[2]types.Type]bool) view {
	switch {
	case from == nil && to == nil:
		return viewSame
	case to == nil:
		return viewRead
	case from == nil:
		return viewBad
	case types.Identical(from, to):
		return viewSame
	case isString(from) && pointee(to) != nil:
		return viewBad // code could write the bytes of the string through it
	case isUnsafePointer(to):
		return viewRead // the conversion of what the code reads there is another one
	}
	a, b := pointee(from), pointee(to)
	if a == nil || b == nil {
		return viewBad
	}
	if types.Identical(a, b) || seen[[2]types.Type{a, b}] {
		return viewSame
	}
	seen[[2]types.Type{a, b}] = true
	if viewIn(memPlace{ty: a}, b, seen) != viewSame {
		return viewBad
	}
	if viewIn(memPlace{ty: b}, a, seen) != viewSame {
		return viewRead
	}
	return viewSame
}

// pointee gives the type of the memory of a pointer, a slice or a string, or nil.
func pointee(ty types.Type) types.Type {
	switch u := ty.Underlying().(type) {
	case *types.Pointer:
		return u.Elem()
	case *types.Slice:
		return u.Elem()
	case *types.Basic:
		if u.Info()&types.IsString != 0 {
			return types.Typ[types.Byte]
		}
	}
	return nil
}

// pointerAt gives the type in ty that has a pointer at the byte off, or nil. off is a multiple
// of 8.
func pointerAt(ty types.Type, off int64) types.Type {
	switch u := ty.Underlying().(type) {
	case *types.Struct:
		for i, o := range fieldOffsets(u) {
			f := u.Field(i).Type()
			if o <= off && off < o+layoutSizes.Sizeof(f) {
				return pointerAt(f, off-o)
			}
		}
		return nil
	case *types.Array:
		if n := layoutSizes.Sizeof(u.Elem()); n != 0 {
			return pointerAt(u.Elem(), off%n)
		}
		return nil
	case *types.Interface:
		return ty // both words
	}
	if off == 0 && hasPointers(ty) {
		return ty
	}
	return nil
}

// sizeUnknown tells if ty has a type parameter in it, so that its layout is not known.
func sizeUnknown(ty types.Type) bool {
	found := false
	typesIn(ty, func(ty types.Type) { found = found || isTypeParam(ty) })
	return found
}

func fieldOffsets(s *types.Struct) []int64 {
	var fields []*types.Var
	for f := range s.Fields() {
		fields = append(fields, f)
	}
	return layoutSizes.Offsetsof(fields)
}

func gcd(a, b int64) int64 {
	for b != 0 {
		a, b = b, a%b
	}
	return max(a, -a)
}

// placeFinder finds the memory that a pointer points to.
type placeFinder struct {
	t    *translator
	src  map[types.Object][]ast.Expr // of valueSources
	path map[types.Object]bool
	none bool // the pointer can be nil, or a constant
	away bool // the code adds a number to a pointer that can be nil
	loop bool // a variable gets its value from itself, so each offset is possible
}

// placesOf gives each place that the pointer e, or the number e of one, can point to.
func (t *translator) placesOf(e ast.Expr, src map[types.Object][]ast.Expr) []memPlace {
	p := &placeFinder{t: t, src: src, path: map[types.Object]bool{}}
	out := p.at(e)
	if p.loop {
		for i := range out {
			out[i].mod = 1
		}
	}
	return out
}

// at gives the places that the pointer e points to.
func (p *placeFinder) at(e ast.Expr) []memPlace {
	t := p.t
	e = ast.Unparen(e)
	if isNil(t.info, e) || t.info.Types[e].Value != nil {
		p.none = true
		return nil // no memory: see fromNil, and forgesHere for a number that is not a constant
	}
	unknown := []memPlace{{}}
	ptr, typed := t.typeOf(e).Underlying().(*types.Pointer)
	if typed {
		unknown = []memPlace{{ty: ptr.Elem()}}
	}
	switch x := e.(type) {
	case *ast.UnaryExpr:
		if x.Op == token.AND {
			return p.of(x.X)
		}
	case *ast.CallExpr:
		if t.info.Types[x.Fun].IsType() && len(x.Args) == 1 {
			return p.at(x.Args[0])
		}
		if t.isUnsafeCall(x, "SliceData") {
			p.none = p.none || p.nilSlice(x.Args[0], map[types.Object]bool{})
		}
		if t.isUnsafeCall(x, "Add") {
			off, mod := p.offset(x.Args[1])
			return p.step(x.Args[0], off, mod)
		}
	case *ast.BinaryExpr:
		a, b := x.X, x.Y
		if !t.fromPointer(a, p.src, map[types.Object]bool{}) {
			a, b = b, a
		}
		off, mod := p.offset(b)
		switch x.Op {
		case token.ADD:
			return p.step(a, off, mod)
		case token.SUB:
			return p.step(a, -off, mod)
		}
		return p.step(a, 0, 1)
	case *ast.Ident:
		o := t.info.Uses[x]
		vs := p.src[o]
		if o != nil && t.zeroVars[o] {
			p.none = true
		}
		if o == nil || len(vs) == 0 {
			return unknown
		}
		if p.path[o] {
			p.loop = true
			return nil
		}
		p.path[o] = true
		defer delete(p.path, o)
		var out []memPlace
		for _, v := range vs {
			if v == nil {
				return unknown
			}
			out = append(out, p.at(v)...)
		}
		p.away = p.away || p.none && p.loop // u = u + uintptr(a), from nil
		if !typed && !isUnsafePointer(t.typeOf(x)) {
			out = move(out, 0, 1) // valueSources leaves out u += 8
			p.away = p.away || p.none && t.steppedVars[o]
		}
		if len(out) > maxPlaces {
			return []memPlace{{}}
		}
		return out
	}
	return unknown
}

// nilSlice tells if e can be nil with a type, or a variable that starts as a nil slice or gets
// one.
func (p *placeFinder) nilSlice(e ast.Expr, seen map[types.Object]bool) bool {
	t := p.t
	switch x := ast.Unparen(e).(type) {
	case *ast.CallExpr:
		return t.info.Types[x.Fun].IsType() && len(x.Args) == 1 && p.nilSlice(x.Args[0], seen)
	case *ast.SliceExpr:
		return p.nilSlice(x.X, seen)
	case *ast.Ident:
		o := t.info.Uses[x]
		if isNil(t.info, x) || t.zeroVars[o] {
			return true
		}
		if seen[o] {
			return false
		}
		seen[o] = true
		return slices.ContainsFunc(p.src[o], func(v ast.Expr) bool { return v != nil && p.nilSlice(v, seen) })
	}
	return false
}

// step gives the places at an offset from the pointer e.
func (p *placeFinder) step(e ast.Expr, off, mod int64) []memPlace {
	none := p.none
	p.none = false
	out := move(p.at(e), off, mod)
	p.away = p.away || p.none && (off != 0 || mod != 0)
	p.none = p.none || none
	return out
}

// fromNil tells if the pointer e, or the number e of one, can be a number that the code added
// to a nil pointer. It does not see that a field or a parameter is nil.
func (t *translator) fromNil(e ast.Expr, src map[types.Object][]ast.Expr) bool {
	p := &placeFinder{t: t, src: src, path: map[types.Object]bool{}}
	p.at(e)
	return p.away
}

// of gives the places of the operand e of &e. A field is a place in its struct, since code can
// go from there to the next field.
func (p *placeFinder) of(e ast.Expr) []memPlace {
	t := p.t
	e = ast.Unparen(e)
	base := func(e ast.Expr) []memPlace {
		if _, ok := t.typeOf(e).Underlying().(*types.Pointer); ok {
			return p.at(e)
		}
		return p.of(e)
	}
	switch x := e.(type) {
	case *ast.StarExpr:
		return p.at(x.X)
	case *ast.SelectorExpr:
		sel := t.info.Selections[x]
		if sel == nil {
			break
		}
		out, ty := base(x.X), sel.Recv()
		if q, ok := ty.Underlying().(*types.Pointer); ok {
			ty = q.Elem()
		}
		for _, i := range sel.Index() {
			if q, ok := ty.Underlying().(*types.Pointer); ok {
				ty = q.Elem()
				out = []memPlace{{ty: ty}}
			}
			s, ok := ty.Underlying().(*types.Struct)
			if !ok || sizeUnknown(s) {
				return []memPlace{{ty: t.typeOf(e)}}
			}
			out, ty = move(out, fieldOffsets(s)[i], 0), s.Field(i).Type()
		}
		return out
	case *ast.IndexExpr:
		ty := t.typeOf(x.X).Underlying()
		if q, ok := ty.(*types.Pointer); ok {
			ty = q.Elem().Underlying()
		}
		a, ok := ty.(*types.Array)
		if !ok || sizeUnknown(a) {
			break
		}
		out, size := base(x.X), layoutSizes.Sizeof(a.Elem())
		if v := t.info.Types[x.Index].Value; v != nil {
			i, _ := constant.Int64Val(constant.ToInt(v))
			return move(out, i*size, 0)
		}
		if a.Len()*int64(len(out)) > maxPlaces {
			return move(out, 0, max(size, 1))
		}
		var all []memPlace
		for i := range a.Len() {
			all = append(all, move(out, i*size, 0)...)
		}
		return all
	}
	return []memPlace{{ty: t.typeOf(e)}}
}

// move adds an offset to each place.
func move(ps []memPlace, off, mod int64) []memPlace {
	out := make([]memPlace, len(ps))
	for i, m := range ps {
		out[i] = memPlace{m.ty, m.off + off, gcd(m.mod, mod)}
	}
	return out
}

// offset gives the number e as off + i*mod for some i.
func (p *placeFinder) offset(e ast.Expr) (off, mod int64) {
	t := p.t
	e = ast.Unparen(e)
	if v := t.info.Types[e].Value; v != nil {
		if n, ok := constant.Int64Val(constant.ToInt(v)); ok {
			return n, 0
		}
		return 0, 1
	}
	if sizeUnknown(t.typeOf(e)) || layoutSizes.Sizeof(t.typeOf(e)) != 8 {
		return 0, 1
	}
	switch x := e.(type) {
	case *ast.CallExpr:
		if t.info.Types[x.Fun].IsType() && len(x.Args) == 1 {
			return p.offset(x.Args[0])
		}
	case *ast.BinaryExpr:
		a, m := p.offset(x.X)
		b, n := p.offset(x.Y)
		switch {
		case x.Op == token.ADD:
			return a + b, gcd(m, n)
		case x.Op == token.SUB:
			return a - b, gcd(m, n)
		case x.Op == token.MUL && m == 0:
			return a * b, gcd(a*n, 0)
		case x.Op == token.MUL && n == 0:
			return a * b, gcd(b*m, 0)
		}
	}
	return 0, 1
}

// readsOnlyNumbers tells if the code only reads numbers and copies of values through the pointer e,
// which is in body: *e, e.f, e[i], or v := e and only such reads of v.
func (t *translator) readsOnlyNumbers(e ast.Expr, body ast.Node, parent map[ast.Node]ast.Node) bool {
	up := func(n ast.Node) ast.Node {
		for {
			q, ok := parent[n].(*ast.ParenExpr)
			if !ok {
				return parent[n]
			}
			n = q
		}
	}
	var n ast.Node = e
	for depth := 0; ; depth++ {
		in := false // the parent is a part of the same memory
		q := up(n)
		inner := func(x ast.Expr) bool { return ast.Unparen(x) == ast.Unparen(n.(ast.Expr)) }
		switch x := q.(type) {
		case *ast.StarExpr:
			in = depth == 0
		case *ast.SelectorExpr:
			sel := t.info.Selections[x]
			if sel == nil || sel.Kind() != types.FieldVal {
				return false // a method can take the address
			}
			in = true
			if _, ok := t.typeOf(x.X).Underlying().(*types.Pointer); ok && depth > 0 {
				in = false // the memory of a pointer in the value
			}
		case *ast.IndexExpr:
			if !inner(x.X) {
				break
			}
			ty := t.typeOf(x.X).Underlying()
			if p, ok := ty.(*types.Pointer); ok && depth == 0 {
				ty = p.Elem().Underlying()
			}
			_, in = ty.(*types.Array)
		}
		if in {
			n = q
			continue
		}
		if depth > 0 {
			switch x := q.(type) {
			case *ast.AssignStmt:
				for _, l := range x.Lhs {
					if inner(l) {
						return false
					}
				}
			case *ast.RangeStmt:
				return inner(x.X)
			case *ast.IncDecStmt:
				return false
			case *ast.UnaryExpr:
				return x.Op != token.AND
			case *ast.SliceExpr:
				_, array := t.typeOf(n.(ast.Expr)).Underlying().(*types.Array)
				return !array || !inner(x.X)
			}
			return true
		}
		// The pointer itself.
		as, ok := q.(*ast.AssignStmt)
		if !ok || as.Tok != token.DEFINE || len(as.Lhs) != len(as.Rhs) {
			return false
		}
		for i, r := range as.Rhs {
			if !inner(r) {
				continue
			}
			o := t.info.Defs[as.Lhs[i].(*ast.Ident)]
			if o == nil {
				return false
			}
			ok := true
			ast.Inspect(body, func(m ast.Node) bool {
				if id, is := m.(*ast.Ident); is && t.info.Uses[id] == o {
					ok = ok && t.readsOnlyNumbers(id, body, parent)
				}
				return ok
			})
			return ok
		}
		return false
	}
}
