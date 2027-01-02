package translate

import (
	_ "embed"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// The inputs that a //lean:trusted body reads (issue #897). A trusted function
// is an opaque constant in the model. In GoM that is one value for each value of
// the arguments, so a proof can equate two calls. So a trusted function runs in
// GoIO (inputs.go), unless each thing that its body uses gives the same result
// for the same arguments: the functions of the library in sameStd, the ones that
// go2lean has a model for in GoM, and the code of the program, which stateUses
// follows.

// sameStd are the packages of the standard library whose functions somebody has looked at. For
// each function it tells if it gives the same result for the same arguments. The variables of
// these packages do not change. One that is not in samestd.txt is an input: a new version of Go
// can add a function that reads one (issue #1938).
var sameStd = parseSameStd(sameStdText)

//go:embed samestd.txt
var sameStdText string

func parseSameStd(text string) map[string]map[string]bool {
	out := map[string]map[string]bool{}
	for line := range strings.Lines(text) {
		path, names, ok := strings.Cut(line, ":")
		if !ok || strings.HasPrefix(line, "#") {
			continue
		}
		out[path] = map[string]bool{}
		for _, name := range strings.Fields(names) {
			name, varies := strings.CutPrefix(name, "-")
			out[path][name] = !varies
		}
	}
	return out
}

// sameStdFuncs are functions like the ones of sameStd in other packages. The
// environment has one value for the run (docs/trust.md).
var sameStdFuncs = map[string][]string{
	"os":            {"Getenv", "LookupEnv", "Environ", "Expand", "ExpandEnv", "Exit", "IsNotExist", "IsExist", "IsPermission"},
	"path/filepath": {"Base", "Clean", "Dir", "Ext", "FromSlash", "IsAbs", "IsLocal", "Join", "Match", "Rel", "Split", "SplitList", "ToSlash", "VolumeName"},
	"runtime":       {"GC", "Gosched", "KeepAlive"},
	"time":          {"Date", "FixedZone", "Parse", "ParseDuration", "ParseInLocation", "Sleep", "Unix", "UnixMicro", "UnixMilli"},
	"log":           {"SetFlags", "SetPrefix", "SetOutput"},
	"unsafe":        nil,
}

// readsUnseen tells if n, a node of a body, reads an input: something that can
// give another result the next time with the same arguments.
func (b *bodyFlow) readsUnseen(n ast.Node) bool {
	t := b.t
	if b.showsHidden(n) || b.comparesAddress(n) {
		return true
	}
	switch n := n.(type) {
	case *ast.SelectStmt, *ast.GoStmt:
		return true // the order of the goroutines
	case *ast.RangeStmt:
		if _, ok := t.typeOf(n.X).Underlying().(*types.Map); ok {
			return !b.anyOrder(n)
		}
	case *ast.CallExpr:
		// The functions that go over a map in its order have rules of their
		// own here: sortedKeys, and a function literal that shows no order.
		if t.inputCall(n) && !t.mapOrderCall(n) {
			return true
		}
		if tv := t.info.Types[n.Fun]; tv.IsType() {
			return isUintptr(tv.Type) && !isUintptr(t.typeOf(n.Args[0])) && isUnsafePointer(t.typeOf(n.Args[0])) // an address
		}
		fn := t.callee(n)
		if fn == nil || fn.Pkg() == nil {
			return false
		}
		switch fn.Pkg().Path() {
		case "fmt":
			if slices.Contains([]string{"Print", "Printf", "Println"}, fn.Name()) {
				return !b.dropsResults(n) // the text goes only to the output
			}
			return b.printsAddress(n)
		case "text/template", "html/template":
			// {{printf "%p" .X}} in the text of the template.
			return (fn.Name() == "Execute" || fn.Name() == "ExecuteTemplate") && holdsReference(t.typeOf(n.Args[len(n.Args)-1]))
		}
	case *ast.Ident:
		switch o := t.info.Uses[n].(type) {
		case *types.Var:
			if o.IsField() || o.Pkg() == nil || !isGlobalVar(o) {
				return false
			}
			if o.Pkg() == t.pkg || t.isDep(o.Pkg()) {
				return isStateful(t, o.Type())
			}
			if isError(o.Type()) {
				return false
			}
			_, ok := sameStd[o.Pkg().Path()]
			return !ok && !(o.Pkg().Path() == "os" && o.Name() == "Args") &&
				!(o.Pkg().Path() == "time" && slices.Contains([]string{"UTC", "Local"}, o.Name()))
		case *types.Func:
			fn := o.Origin()
			if fn.Pkg() == nil || fn.Pkg() == t.pkg || t.isDep(fn.Pkg()) {
				return false // stateUses follows it
			}
			if name := fn.FullName(); name == "maps.DeleteFunc" || name == "maps.EqualFunc" {
				return !b.eachEntry(n) // the order of the calls
			}
			if c := b.callOf(n); c != nil && !t.otherModule(fn.Pkg()) && t.modelsCall(c) {
				return false // inputCall has the inputs of the models
			}
			if fn.Pkg().Path() == "fmt" && b.callOf(n) == nil {
				return true // f := fmt.Sprint: go2lean does not see what a call of f prints
			}
			return !t.isSameStd(fn) && !b.sortedKeys(n)
		}
	}
	return false
}

// eachEntry tells if id names a function of package maps in a call with a function literal that
// does the same for each entry, in each order. It assigns only variables of its own, uses no
// memory from outside (the map changes while maps.DeleteFunc runs), cannot panic (the order says
// what is done before the panic), has no loop, and calls nothing but conversions, len and
// functions of the library that only read.
func (b *bodyFlow) eachEntry(id *ast.Ident) bool {
	t := b.t
	c := b.callOf(id)
	if c == nil {
		return false
	}
	lit, ok := ast.Unparen(c.Args[len(c.Args)-1]).(*ast.FuncLit)
	if !ok {
		return false
	}
	own := func(o types.Object) bool { return lit.Pos() <= o.Pos() && o.Pos() < lit.End() }
	assigns := func(e ast.Expr) bool {
		x, ok := ast.Unparen(e).(*ast.Ident)
		return ok && (x.Name == "_" || own(t.info.ObjectOf(x)))
	}
	calls := func(c *ast.CallExpr) bool {
		if tv := t.info.Types[c.Fun]; tv.IsType() {
			_, array := tv.Type.Underlying().(*types.Array) // it panics for a short slice
			_, ptr := tv.Type.Underlying().(*types.Pointer)
			return !array && !ptr
		}
		fn := t.callee(c)
		if fn == nil || fn.Pkg() == nil {
			return isBuiltinCall(t.info, c, "len")
		}
		return slices.Contains([]string{"strings", "strconv", "unicode", "unicode/utf8", "cmp"}, fn.Pkg().Path()) && fn.Signature().Recv() == nil &&
			pureStdFuncs[fn.Pkg().Path()+"."+fn.Name()] && !panicStd[fn.Pkg().Path()+"."+fn.Name()] || fn.Pkg().Path() == "cmp"
	}
	same := true
	ast.Inspect(lit.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case nil, *ast.BlockStmt, *ast.IfStmt, *ast.ReturnStmt, *ast.CaseClause, *ast.ExprStmt, *ast.DeclStmt, *ast.GenDecl, *ast.ValueSpec,
			*ast.BasicLit, *ast.ParenExpr, *ast.ArrayType, *ast.MapType, *ast.StructType, *ast.FieldList, *ast.Field, *ast.InterfaceType:
		case *ast.Ident:
			if v, ok := t.info.Uses[n].(*types.Var); ok && !v.IsField() {
				same = same && (own(v) || !holdsVisible(v.Type()))
			}
		case *ast.SelectorExpr:
			s := t.info.Selections[n]
			same = same && (s == nil || !s.Indirect())
		case *ast.AssignStmt:
			for _, l := range n.Lhs {
				same = same && assigns(l)
			}
			same = same && n.Tok != token.QUO_ASSIGN && n.Tok != token.REM_ASSIGN && n.Tok != token.SHL_ASSIGN && n.Tok != token.SHR_ASSIGN
		case *ast.IncDecStmt:
			same = same && assigns(n.X)
		case *ast.SwitchStmt:
			same = same && (n.Tag == nil || !holdsIface(t.typeOf(n.Tag)))
		case *ast.BinaryExpr:
			switch n.Op {
			case token.QUO, token.REM, token.SHL, token.SHR:
				v := t.info.Types[n.Y].Value // a zero or a negative one does not compile
				same = same && (v != nil || t.info.Types[n].Value != nil || isFloat(t.typeOf(n)) && n.Op == token.QUO)
			case token.EQL, token.NEQ:
				same = same && (isNil(t.info, n.X) || isNil(t.info, n.Y) || !holdsIface(t.typeOf(n.X)) && !holdsIface(t.typeOf(n.Y)))
			}
		case *ast.UnaryExpr:
			same = same && n.Op != token.AND && n.Op != token.ARROW
		case *ast.CallExpr:
			same = same && calls(n)
		default: // a loop, an index, a slice expression, a type assertion, a literal, ...
			same = false
		}
		return same
	})
	return same
}

// holdsIface tells if == of two values of type ty can panic: an interface can have a value that
// cannot be compared.
func holdsIface(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) { found = found || isTypeParam(ty) || types.IsInterface(ty) })
	return found
}

// showsEmpty are the functions of the standard library, except reflect and fmt,
// that can give another result for a nil slice than for an empty one that is
// not nil.
var showsEmpty = map[string][]string{
	"encoding/asn1": {"Marshal", "MarshalWithParams"},
	"encoding/json": {"Marshal", "MarshalIndent", "Encoder.Encode", "RawMessage.MarshalJSON"},
	"encoding/xml":  {"Marshal", "MarshalIndent", "Encoder.Encode", "Encoder.EncodeElement"},
	"go/ast":        {"Fprint", "Print"},
	"html/template": {"Template.Execute", "Template.ExecuteTemplate"},
	"text/template": {"Template.Execute", "Template.ExecuteTemplate"},
}

// showsHidden tells if n reads something of a slice that the model does not
// have (issue #988): the capacity, or whether an empty slice is nil. Two
// arguments that are equal in the model can differ in it, so a function that
// reads it can give two results for them, as for an input.
func (b *bodyFlow) showsHidden(n ast.Node) bool {
	t := b.t
	switch n := n.(type) {
	case *ast.BinaryExpr:
		s := n.X
		if isNil(t.info, s) {
			s = n.Y
		} else if !isNil(t.info, n.Y) {
			return false
		}
		return isSliceType(t.typeOf(s)) && !t.nilFactOf(s)
	case *ast.SwitchStmt:
		// switch s { case nil: } compares s with nil.
		return n.Tag != nil && isSliceType(t.typeOf(n.Tag)) && !t.nilFactOf(n.Tag)
	case *ast.CallExpr:
		if isBuiltinCall(t.info, n, "cap") {
			return isSliceType(t.typeOf(n.Args[0]))
		}
		if t.pointerOfEmpty(n) {
			return !t.nilFactOf(n.Args[0]) && !b.keepsPointer(n)
		}
		if b.readsHeader(n) {
			return true
		}
		if t.isUnsafeCall(n, "StringData") {
			// The pointer of an empty string is nil or not, as the one of the slice
			// that the string is from.
			return !b.keepsPointer(n)
		}
		fn, args := t.calledWith(n)
		if fn == nil || !canShowEmpty(fn) {
			return false
		}
		if fn.Pkg().Path() == "fmt" {
			// The format is the parameter before the last one.
			if i := fn.Type().(*types.Signature).Params().Len() - 2; i >= len(n.Args) || !sharpFormat(t.info.Types[n.Args[i]]) {
				return false
			}
		}
		return slices.ContainsFunc(args, t.hidesNil) && !b.showsNothing(n, fn)
	case *ast.Ident:
		// The function as a value: go2lean does not follow the calls of it.
		fn, ok := t.info.Uses[n].(*types.Func)
		return ok && (givesCap(fn) || canShowEmpty(fn) && b.callOf(n) == nil)
	}
	return false
}

// capNames are the methods of the library that give the capacity of the memory in a value.
var capNames = []string{"(*bytes.Buffer).Cap", "(*bytes.Buffer).Available", "(*strings.Builder).Cap"}

// givesCap tells if fn gives the capacity of a buffer, or is a method of an interface that can.
func givesCap(fn *types.Func) bool {
	if recv := fn.Signature().Recv(); recv != nil && types.IsInterface(recv.Type()) {
		return (fn.Name() == "Cap" || fn.Name() == "Available") && sigKey(fn.Signature()) == ":int"
	}
	return slices.Contains(capNames, fn.FullName())
}

// readsHeader tells if the conversion c can show, through unsafe, a pointer as a number, or the
// pointer or the capacity in the header of a slice or a string (issue #1076). The conversions
// of an unsafe.Pointer to *T say what the code reads there. Code that gets the unsafe.Pointer
// in another way can read all of it.
func (b *bodyFlow) readsHeader(c *ast.CallExpr) bool {
	t := b.t
	if !t.info.Types[c.Fun].IsType() {
		return false
	}
	to, isPtr := t.typeOf(c).Underlying().(*types.Pointer)
	if !(isPtr && isUnsafePointer(t.typeOf(c.Args[0]))) && !isUnsafePointer(t.typeOf(c)) {
		return false
	}
	if b.sources == nil {
		b.sources = t.valueSources(b.fd)
	}
	own := b.ownHeader(c.Args[0])
	for _, m := range t.placesOf(c.Args[0], b.sources) {
		switch {
		case m.ty == nil || sizeUnknown(m.ty):
		case !isPtr:
			if !own && hasHeader(m.ty) && !b.followsPointer(c, map[*types.Var]bool{}) {
				return true
			}
		case showsWords(m, b.seenThrough(c, to.Elem(), m.ty), b.fieldOf(c), own):
			return true
		}
	}
	return false
}

// ownHeader tells if e is &s, with conversions, for a slice s that the body made.
func (b *bodyFlow) ownHeader(e ast.Expr) bool {
	switch x := ast.Unparen(e).(type) {
	case *ast.CallExpr:
		return b.t.info.Types[x.Fun].IsType() && b.ownHeader(x.Args[0])
	case *ast.UnaryExpr:
		v := b.rootVar(x.X)
		return isSliceType(b.t.typeOf(x.X)) && v != nil && b.isFresh(v)
	}
	return false
}

// seenThrough gives the type of the memory that the code sees through the pointer c to a value of
// type to, which points into a value of type in: more than one such value for unsafe.Slice(c, n).
func (b *bodyFlow) seenThrough(c *ast.CallExpr, to, in types.Type) types.Type {
	t := b.t
	call, ok := b.outer(c).(*ast.CallExpr)
	if !ok || !t.isUnsafeCall(call, "Slice") && !t.isUnsafeCall(call, "String") || ast.Unparen(call.Args[0]) != c || sizeUnknown(to) || layoutSizes.Sizeof(to) <= 0 {
		return to
	}
	n := layoutSizes.Sizeof(in)/layoutSizes.Sizeof(to) + 1
	if v := t.info.Types[call.Args[1]].Value; v != nil {
		if k, ok := constant.Int64Val(constant.ToInt(v)); ok && k < n {
			n = max(k, 0)
		}
	}
	return types.NewArray(to, n)
}

// fieldOf gives the field that the code around the pointer e to a struct takes, if that is all
// that it does, or nil.
func (b *bodyFlow) fieldOf(e ast.Expr) *types.Var {
	if sel, ok := b.outer(e).(*ast.SelectorExpr); ok {
		if v, ok := b.t.info.Uses[sel.Sel].(*types.Var); ok {
			return v
		}
	}
	return nil
}

// followsPointer tells if the body uses the unsafe.Pointer, or the pointer that it becomes, only
// to read or write there, or in a conversion or an arithmetic that placesOf follows.
func (b *bodyFlow) followsPointer(e ast.Expr, seen map[*types.Var]bool) bool {
	t := b.t
	local := func(id *ast.Ident) bool {
		v, ok := t.info.ObjectOf(id).(*types.Var)
		if !ok || isGlobalVar(v) {
			return id.Name == "_"
		}
		if seen[v] {
			return true
		}
		seen[v] = true
		return !slices.ContainsFunc(b.uses[v], func(id *ast.Ident) bool { return !b.isTarget(id) && !b.followsPointer(id, seen) })
	}
	switch p := b.outer(e).(type) {
	case *ast.StarExpr, *ast.IndexExpr:
		return true
	case *ast.SelectorExpr:
		s := t.info.Selections[p]
		return s != nil && s.Kind() == types.FieldVal
	case *ast.BinaryExpr:
		return !isUintptr(t.typeOf(p)) || b.followsPointer(p, seen)
	case *ast.CallExpr:
		if (t.isUnsafeCall(p, "Slice") || t.isUnsafeCall(p, "String")) && ast.Unparen(p.Args[0]) == ast.Unparen(e) {
			return true // seenThrough
		}
		return (t.info.Types[p.Fun].IsType() || t.isUnsafeCall(p, "Add") && ast.Unparen(p.Args[0]) == ast.Unparen(e)) && b.followsPointer(p, seen)
	case *ast.AssignStmt:
		for i, r := range p.Rhs {
			if ast.Unparen(r) == ast.Unparen(e) && len(p.Lhs) == len(p.Rhs) {
				id, ok := ast.Unparen(p.Lhs[i]).(*ast.Ident)
				return ok && local(id)
			}
		}
	case *ast.ValueSpec:
		for i, r := range p.Values {
			if ast.Unparen(r) == ast.Unparen(e) && len(p.Names) == len(p.Values) {
				return local(p.Names[i])
			}
		}
	}
	return false
}

// showsWords tells if code that sees the memory m as a value of type to, or only its field, sees
// a word of a pointer as a number, or the pointer or the capacity in a header other than as a
// part of a header. own: the body made the slice, so its capacity is nothing new.
func showsWords(m memPlace, to types.Type, field *types.Var, own bool) bool {
	if sizeUnknown(to) {
		return hasPointers(m.ty)
	}
	size, at, limit := layoutSizes.Sizeof(m.ty), int64(0), layoutSizes.Sizeof(to)
	if s, ok := to.Underlying().(*types.Struct); ok && field != nil {
		for i, o := range fieldOffsets(s) {
			if s.Field(i) == field {
				at, to, limit = o, field.Type(), layoutSizes.Sizeof(field.Type())
			}
		}
	}
	if size <= 0 || !hasPointers(m.ty) {
		return false
	}
	step := size
	if m.mod != 0 {
		step = gcd(size, m.mod)
	}
	if limit < 0 || size/step*(limit/8+1) > 64*maxPlaces {
		return true
	}
	isHeader := func(ty types.Type) bool { return ty != nil && (isString(ty) || isSliceType(ty)) }
	for start := ((m.off+at)%step + step) % step; start < size; start += step {
		off := start
		if m.mod == 0 {
			off = ((m.off+at)%size + size) % size
		}
		for w := off &^ 7; w < off+limit; w += 8 {
			var r types.Type
			sameCap := false
			if off%8 == 0 {
				r, sameCap = pointerAt(to, w-off), capAt(to, w-off)
			}
			if p := pointerAt(m.ty, w%size); p != nil && (r == nil || isHeader(p) && !isHeader(r)) {
				return true
			}
			if capAt(m.ty, w%size) && !sameCap && !own {
				return true
			}
		}
		if m.mod == 0 {
			break
		}
	}
	return false
}

// capAt tells if ty has the capacity of a slice at the byte off.
func capAt(ty types.Type, off int64) bool {
	switch u := ty.Underlying().(type) {
	case *types.Slice:
		return off == 16
	case *types.Struct:
		for i, o := range fieldOffsets(u) {
			if f := u.Field(i).Type(); o <= off && off < o+layoutSizes.Sizeof(f) {
				return capAt(f, off-o)
			}
		}
	case *types.Array:
		if n := layoutSizes.Sizeof(u.Elem()); n != 0 {
			return capAt(u.Elem(), off%n)
		}
	}
	return false
}

// hasHeader tells if a value of type ty is a slice or a string, or has a slice in itself, with no
// pointer between.
func hasHeader(ty types.Type) bool { return isString(ty) || hasSlice(ty) }

func hasSlice(ty types.Type) bool {
	switch u := ty.Underlying().(type) {
	case *types.Slice:
		return true
	case *types.Array:
		return hasSlice(u.Elem())
	case *types.Struct:
		for v := range u.Fields() {
			if hasSlice(v.Type()) {
				return true
			}
		}
	}
	return false
}

// comparesAddress tells if n compares two addresses. Two pointers that are equal
// in the model, because the values behind them are equal, can be two addresses in
// Go or one, so a function that compares them can give two results for arguments
// that are equal in the model (issue #1381). The comparison is ==, != or a switch, the use of a
// map or a sync.Map with addresses in its keys, an instance of a generic function or type that
// can compare such a type (slices.Contains, maps.Equal), or errors.Is. The model
// has the address of a //lean:heap node, the identity of a sentinel error, and nil.
func (b *bodyFlow) comparesAddress(n ast.Node) bool {
	t := b.t
	switch n := n.(type) {
	case *ast.BinaryExpr:
		return (n.Op == token.EQL || n.Op == token.NEQ) && t.addressesIn(n.X, n.Y)
	case *ast.SwitchStmt:
		if n.Tag == nil {
			return false
		}
		for _, c := range n.Body.List {
			if slices.ContainsFunc(c.(*ast.CaseClause).List, func(e ast.Expr) bool { return t.addressesIn(n.Tag, e) }) {
				return true
			}
		}
	case *ast.CallExpr:
		if fn := t.callee(n); fn != nil && len(n.Args) > 0 {
			switch {
			case fn.FullName() == "errors.Is" && len(n.Args) == 2 && t.addressesIn(n.Args[0], n.Args[1]):
				return true
			case fn.FullName() == "reflect.DeepEqual" && slices.ContainsFunc(n.Args, func(e ast.Expr) bool { return holdsNaN(t.typeOf(e)) }):
				return true // equal addresses are equal, also with a NaN behind them
			case strings.HasPrefix(fn.FullName(), "(*sync.Map).") && holdsAddress(t.typeOf(n.Args[0])):
				return true // a key
			}
		}
		return t.addressKeys(t.info.TypeOf(n))
	case *ast.Ident:
		if fn, ok := t.info.Uses[n].(*types.Func); ok && fn.FullName() == "errors.Is" && b.callOf(n) == nil {
			return true // a function value: go2lean does not follow its calls
		}
		// The instance can be of a function, or of a type that the body names.
		if inst, ok := t.info.Instances[n]; ok && t.comparesArgs(t.info.Uses[n], inst.TypeArgs) {
			return true
		}
		return t.addressKeys(t.info.TypeOf(n))
	case *ast.SelectorExpr, *ast.CompositeLit:
		return t.addressKeys(t.info.TypeOf(n.(ast.Expr)))
	}
	return false
}

// holdsNaN tells if a value of type ty can have a NaN, or a function, behind an address.
func holdsNaN(ty types.Type) bool {
	memory, nan := false, false
	typesIn(ty, func(ty types.Type) {
		switch u := ty.Underlying().(type) {
		case *types.Pointer, *types.Slice, *types.Map:
			memory = true
		case *types.Interface, *types.Signature:
			memory, nan = true, true
		case *types.Basic:
			nan = nan || u.Info()&(types.IsFloat|types.IsComplex) != 0
		}
	})
	return memory && nan
}

// addressesIn tells if x == y can compare two addresses that the model does not have.
func (t *translator) addressesIn(x, y ast.Expr) bool {
	if isNil(t.info, x) || isNil(t.info, y) {
		return false
	}
	for _, e := range []ast.Expr{x, y} {
		if t.isSentinelVar(e) {
			return false
		}
		// An interface has an address in it only if the other side has one.
		if !holdsAddress(t.typeOf(e)) {
			return false
		}
	}
	return true
}

// isSentinelVar tells if e names an error of a package-level variable that is a
// sentinel: the model has its identity. The variables of the library count too,
// also one with no model, because the model makes no other error equal to it.
// (pkgVars, which finds the sentinels of the package, runs later.)
func (t *translator) isSentinelVar(e ast.Expr) bool {
	if _, _, ok := t.sentinel(e); ok {
		return true
	}
	var id *ast.Ident
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		id = e
	case *ast.SelectorExpr:
		id = e.Sel
	default:
		return false
	}
	v, ok := t.info.Uses[id].(*types.Var)
	if !ok || !isGlobalVar(v) || !isError(v.Type()) {
		return false
	}
	return v.Pkg() == t.pkg && t.constError(v) || isStdPath(v.Pkg().Path())
}

// holdsAddress tells if == of two values of type ty can compare two addresses. The
// types of package reflect are the same for the same Go type.
func holdsAddress(ty types.Type) (found bool) {
	if ty == nil || isHeapPtr(ty) {
		return false
	}
	if n, ok := types.Unalias(ty).(*types.Named); ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "reflect" && n.Obj().Name() == "Type" {
		return false
	}
	switch u := ty.Underlying().(type) {
	case *types.Pointer, *types.Chan:
		return true
	case *types.Interface:
		return !isTypeParam(ty)
	case *types.Basic:
		return u.Kind() == types.UnsafePointer
	case *types.Array:
		return holdsAddress(u.Elem())
	case *types.Struct:
		for i := range u.NumFields() {
			found = found || holdsAddress(u.Field(i).Type())
		}
	}
	return found
}

// addressKeys tells if ty is a map with addresses in its keys, or an instance of a
// generic type that can compare addresses.
func (t *translator) addressKeys(ty types.Type) bool {
	if ty == nil {
		return false
	}
	if p, ok := ty.Underlying().(*types.Pointer); ok {
		ty = p.Elem()
	}
	if n, ok := types.Unalias(ty).(*types.Named); ok && t.comparesArgs(n.Origin().Obj(), n.TypeArgs()) {
		return true
	}
	m, ok := ty.Underlying().(*types.Map)
	return ok && holdsAddress(m.Key())
}

// comparesArgs tells if a type argument of the generic function or type o has an
// address, and the constraint lets o compare it.
func (t *translator) comparesArgs(o types.Object, args *types.TypeList) bool {
	if o == nil || args.Len() == 0 {
		return false
	}
	var params *types.TypeParamList
	switch ty := types.Unalias(o.Type()).(type) {
	case *types.Signature:
		params = ty.TypeParams()
	case *types.Named:
		params = ty.Origin().TypeParams()
	}
	for i := range min(params.Len(), args.Len()) {
		if types.Comparable(params.At(i)) && holdsAddress(args.At(i)) {
			return true
		}
	}
	return false
}

// calledWith gives the function or the method that c calls, and the values that it can
// show: the arguments, and for MarshalJSON the receiver. It also follows a method expression:
// (*json.Encoder).Encode(e, s).
func (t *translator) calledWith(c *ast.CallExpr) (*types.Func, []ast.Expr) {
	if fn := t.callee(c); fn != nil {
		if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && fn.Name() == "MarshalJSON" {
			return fn, append([]ast.Expr{sel.X}, c.Args...)
		}
		return fn, c.Args
	}
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
		if s := t.info.Selections[sel]; s != nil && s.Kind() == types.MethodExpr {
			fn := s.Obj().(*types.Func)
			if fn.Name() != "MarshalJSON" && len(c.Args) > 0 {
				return fn, c.Args[1:]
			}
			return fn, c.Args
		}
	}
	return nil, nil
}

// quietValue are the methods of reflect.Value that give or write the same for a
// nil slice and for an empty one that is not nil. IsNil, IsZero, Cap, Interface,
// Slice and the others can show it.
var quietValue = []string{"Bool", "CanAddr", "CanInterface", "CanSet", "Elem", "Field", "Float", "Index", "Int", "IsValid", "Kind", "Len",
	"NumField", "SetBool", "SetFloat", "SetInt", "SetString", "SetUint", "String", "Type", "Uint"}

// showsNothing tells if the call c of fn, a function of canShowEmpty, shows
// nothing of its arguments to the body: a Marshal whose results nothing uses
// (stateUses follows the methods that it calls), or a reflect.ValueOf on which
// the body calls only methods of quietValue, in one expression.
func (b *bodyFlow) showsNothing(c *ast.CallExpr, fn *types.Func) bool {
	_, dropped := b.parent[c].(*ast.ExprStmt)
	switch fn.FullName() {
	case "encoding/json.Marshal", "encoding/json.MarshalIndent", "encoding/xml.Marshal", "encoding/xml.MarshalIndent", "encoding/asn1.Marshal":
		return dropped
	case "reflect.ValueOf":
	default:
		return false
	}
	for !dropped {
		sel, ok := b.parent[c].(*ast.SelectorExpr)
		if !ok || !slices.Contains(quietValue, sel.Sel.Name) {
			return false
		}
		if c, ok = b.parent[sel].(*ast.CallExpr); !ok || c.Fun != sel {
			return false // a method value
		}
		if types.TypeString(b.t.typeOf(c), nil) != "reflect.Value" {
			return true
		}
		_, dropped = b.parent[c].(*ast.ExprStmt)
	}
	return true
}

// pointerOfEmpty tells if c gives a pointer for a slice that is nil only for a nil
// slice: unsafe.SliceData(s), or a conversion of s to a pointer to an array of no
// elements.
func (t *translator) pointerOfEmpty(c *ast.CallExpr) bool {
	if len(c.Args) != 1 || !isSliceType(t.typeOf(c.Args[0])) {
		return false
	}
	if tv := t.info.Types[c.Fun]; tv.IsType() {
		p, ok := tv.Type.Underlying().(*types.Pointer)
		return ok && isArrayOf(p.Elem(), 0)
	}
	return t.isUnsafeCall(c, "SliceData")
}

func isArrayOf(ty types.Type, n int64) bool {
	a, ok := ty.Underlying().(*types.Array)
	return ok && a.Len() == n
}

// isUnsafeCall tells if c calls the function name of the package unsafe.
func (t *translator) isUnsafeCall(c *ast.CallExpr, name string) bool {
	fun := ast.Unparen(c.Fun)
	if sel, ok := fun.(*ast.SelectorExpr); ok {
		fun = sel.Sel
	}
	id, ok := fun.(*ast.Ident) // unsafe can have a dot import
	if !ok {
		return false
	}
	b, ok := t.info.Uses[id].(*types.Builtin)
	return ok && b.Pkg() == types.Unsafe && b.Name() == name
}

// keepsPointer tells if the pointer that c gives is only the first argument of
// unsafe.String or unsafe.Slice, with the length of the same value: what the body
// does with the string or the slice shows the pointer only in a comparison of the
// slice with nil, unsafe.SliceData or unsafe.StringData, and showsHidden asks about
// each. With another length, the call panics for nil and not for an empty slice that
// has a capacity.
// The value is a variable or a field of one: only then is an equal text an equal value
// (the text of each composite literal is {…}).
func (b *bodyFlow) keepsPointer(c *ast.CallExpr) bool {
	p, ok := b.parent[c].(*ast.CallExpr)
	if !ok || !b.t.isUnsafeCall(p, "String") && !b.t.isUnsafeCall(p, "Slice") {
		return false
	}
	n, ok := ast.Unparen(p.Args[1]).(*ast.CallExpr)
	return ok && isBuiltinCall(b.t.info, n, "len") && isFieldPath(ast.Unparen(c.Args[0])) &&
		types.ExprString(ast.Unparen(n.Args[0])) == types.ExprString(ast.Unparen(c.Args[0]))
}

// showsEmptyMethod tells if a type of the library in showsEmpty has a method of
// this name there.
func showsEmptyMethod(name string) bool {
	for _, keys := range showsEmpty {
		for _, key := range keys {
			if _, m, ok := strings.Cut(key, "."); ok && m == name {
				return true
			}
		}
	}
	return false
}

// canShowEmpty tells if fn is a function of the standard library that can show
// which empty slice an argument is, or a method of an interface that can have a
// value of the library with such a method.
func canShowEmpty(fn *types.Func) bool {
	if recv := fn.Type().(*types.Signature).Recv(); recv != nil && types.IsInterface(recv.Type()) {
		return showsEmptyMethod(fn.Name())
	}
	if fn.Pkg() == nil {
		return false
	}
	switch path, key := fn.Pkg().Path(), funcKey(fn); path {
	case "fmt":
		return slices.Contains([]string{"Appendf", "Errorf", "Fprintf", "Printf", "Sprintf"}, key) // %#v
	case "reflect":
		return key != "TypeOf" && fn.Type().(*types.Signature).Params().Len() > 0
	default:
		return slices.Contains(showsEmpty[path], key)
	}
}

// nilFactOf tells if the program shows which empty slice an empty s is.
func (t *translator) nilFactOf(s ast.Expr) bool {
	return t.nilExprHas(s, nilIfEmpty) || t.nilExprHas(s, notNil)
}

// hidesNil tells if the value e can have an empty slice in it, for which the
// program does not show if it is nil.
func (t *translator) hidesNil(e ast.Expr) bool {
	ty := t.typeOf(e)
	if s, ok := ty.Underlying().(*types.Slice); ok && t.nilFactOf(e) {
		ty = s.Elem()
	}
	return t.holdsAny(ty) || holdsSlice(ty)
}

func holdsSlice(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) { found = found || isSliceType(ty) })
	return found
}

// sharpFormat tells if the format can have the verb %#v.
func sharpFormat(tv types.TypeAndValue) bool {
	return tv.Value == nil || strings.Contains(tv.Value.ExactString(), "#")
}

func isUnsafePointer(ty types.Type) bool {
	b, ok := ty.Underlying().(*types.Basic)
	return ok && b.Kind() == types.UnsafePointer
}

// isSameStd tells if the function fn is one of the standard library that gives
// the same result for the same arguments.
func (t *translator) isSameStd(fn *types.Func) bool {
	path, key := fn.Pkg().Path(), funcKey(fn)
	if t.otherModule(fn.Pkg()) {
		return false
	}
	if same, ok := sameStd[path]; ok {
		return same[key]
	}
	if path == "time" && fn.Type().(*types.Signature).Recv() != nil {
		recv, _, _ := strings.Cut(key, ".")
		return slices.Contains([]string{"Duration", "Location", "Month", "Time", "Weekday"}, recv)
	}
	return slices.Contains(sameStdFuncs[path], key)
}

// callOf gives the call whose function the identifier id names, or nil.
func (b *bodyFlow) callOf(id *ast.Ident) *ast.CallExpr {
	var e ast.Expr = id
	for {
		switch p := b.parent[e].(type) {
		case *ast.SelectorExpr:
			if p.Sel != e {
				return nil
			}
			e = p
		case *ast.ParenExpr:
			e = p
		case *ast.IndexExpr, *ast.IndexListExpr:
			e = p.(ast.Expr)
		case *ast.CallExpr:
			if p.Fun == e {
				return p
			}
			return nil
		default:
			return nil
		}
	}
}

// sortedKeys tells if id is the function of maps.Keys(m) or maps.Values(m) in
// a call of slices.Sorted.
func (b *bodyFlow) sortedKeys(id *ast.Ident) bool {
	c := b.callOf(id)
	if c == nil {
		return false
	}
	up, ok := b.parent[c].(*ast.CallExpr)
	if !ok || up.Fun == c {
		return false
	}
	fn := b.t.callee(up)
	s, ok := b.t.typeOf(up).Underlying().(*types.Slice)
	return fn != nil && fn.FullName() == "slices.Sorted" && ok && !isFloat(s.Elem())
}

// anyOrder tells if the loop n over a map gives the same for each order of
// the entries: it only adds integers, writes an element for the key, or
// appends to a slice that the next statement sorts.
func (b *bodyFlow) anyOrder(n *ast.RangeStmt) bool {
	t := b.t
	key, _ := n.Key.(*ast.Ident)
	fine, memory := true, false
	if n.Tok == token.ASSIGN {
		for _, l := range []ast.Expr{n.Key, n.Value} {
			fine = fine && (l == nil || isIdent(l) && ast.Unparen(l).(*ast.Ident).Name == "_") // else the last entry
		}
	}
	ops := map[types.Object]token.Token{}
	// adds records x op= …: with two operators the order can change x.
	adds := func(x ast.Expr, op token.Token) {
		if !isIdent(x) || !isInteger(t.typeOf(x)) {
			fine = false
			return
		}
		o := t.info.ObjectOf(ast.Unparen(x).(*ast.Ident))
		if was, ok := ops[o]; ok && was != op {
			fine = false
		}
		ops[o] = op
	}
	var stmt func(s ast.Stmt)
	stmt = func(s ast.Stmt) {
		switch s := s.(type) {
		case nil, *ast.EmptyStmt:
		case *ast.BlockStmt:
			for _, s := range s.List {
				stmt(s)
			}
		case *ast.IfStmt:
			fine = fine && s.Init == nil && !hasCall(t.info, s.Cond) && !b.readsOuterWrites(s.Cond, n)
			stmt(s.Body)
			if s.Else != nil {
				stmt(s.Else)
			}
		case *ast.BranchStmt:
			fine = fine && s.Tok == token.CONTINUE && s.Label == nil
		case *ast.IncDecStmt:
			adds(s.X, token.ADD_ASSIGN)
		case *ast.AssignStmt:
			if len(s.Lhs) != 1 || hasCallOtherThanAppend(t.info, s.Rhs[0]) || b.readsOuterWrites(s.Rhs[0], n) {
				fine = false
				return
			}
			switch s.Tok {
			case token.ADD_ASSIGN, token.OR_ASSIGN, token.AND_ASSIGN, token.XOR_ASSIGN:
				adds(s.Lhs[0], s.Tok)
			case token.ASSIGN:
				memory = true
				switch l := s.Lhs[0].(type) {
				case *ast.IndexExpr:
					_, isMap := t.typeOf(l.X).Underlying().(*types.Map)
					id, _ := l.Index.(*ast.Ident)
					fine = fine && isMap && isIdent(l.X) && id != nil && key != nil && t.info.Uses[id] == t.info.Defs[key] && t.info.Defs[key] != nil &&
						!slices.ContainsFunc(b.uses[t.info.ObjectOf(id).(*types.Var)], b.isTarget)
				case *ast.Ident:
					c, ok := ast.Unparen(s.Rhs[0]).(*ast.CallExpr)
					fine = fine && ok && isBuiltinCall(t.info, c, "append") && types.ExprString(c.Args[0]) == l.Name && b.sortsNext(n, t.info.Uses[l])
				default:
					fine = false
				}
			default:
				fine = false
			}
		default:
			fine = false
		}
	}
	stmt(n.Body)
	return fine && !b.readsAlias(n, memory)
}

// readsAlias tells if the loop n over a map can read, with another name, what
// it writes: a variable through a pointer, or with memory (the loop writes
// elements) an element or the length of a slice or a map.
func (b *bodyFlow) readsAlias(n *ast.RangeStmt, memory bool) (reads bool) {
	t := b.t
	ast.Inspect(n.Body, func(x ast.Node) bool {
		switch x := x.(type) {
		case *ast.StarExpr:
			reads = true
		case *ast.SelectorExpr:
			s := t.info.Selections[x]
			reads = reads || s != nil && s.Indirect()
		case *ast.IndexExpr:
			reads = reads || memory && !b.isTargetExpr(x)
		case *ast.CallExpr:
			reads = reads || memory && isBuiltinCall(t.info, x, "len") && !isString(t.typeOf(x.Args[0]))
		}
		return true
	})
	return reads
}

// isTargetExpr tells if the code gives the place e a value.
func (b *bodyFlow) isTargetExpr(e ast.Expr) bool {
	as, ok := b.parent[e].(*ast.AssignStmt)
	return ok && slices.Contains(as.Lhs, e)
}

// readsOuterWrites tells if e reads a variable that the loop n writes, other
// than the first argument of an append.
func (b *bodyFlow) readsOuterWrites(e ast.Expr, n *ast.RangeStmt) (reads bool) {
	if c, ok := ast.Unparen(e).(*ast.CallExpr); ok && isBuiltinCall(b.t.info, c, "append") {
		for _, a := range c.Args[1:] {
			reads = reads || b.readsOuterWrites(a, n)
		}
		return reads
	}
	ast.Inspect(e, func(x ast.Node) bool {
		if id, ok := x.(*ast.Ident); ok {
			if v, ok := b.t.info.Uses[id].(*types.Var); ok {
				for _, u := range b.uses[v] {
					reads = reads || n.Body.Pos() <= u.Pos() && u.Pos() < n.Body.End() && b.isTarget(u)
				}
			}
		}
		return true
	})
	return reads
}

func hasCallOtherThanAppend(info *types.Info, e ast.Expr) bool {
	if c, ok := ast.Unparen(e).(*ast.CallExpr); ok && isBuiltinCall(info, c, "append") {
		return slices.ContainsFunc(c.Args, func(a ast.Expr) bool { return hasCall(info, a) })
	}
	return hasCall(info, e)
}

// sortsNext tells if the statement after the loop n sorts the variable o of
// strings or numbers, so that its elements are in one order.
func (b *bodyFlow) sortsNext(n *ast.RangeStmt, o types.Object) bool {
	es, ok := b.next(n).(*ast.ExprStmt)
	if !ok {
		return false
	}
	c, ok := es.X.(*ast.CallExpr)
	if !ok || len(c.Args) != 1 || !isIdent(c.Args[0]) || b.t.info.Uses[c.Args[0].(*ast.Ident)] != o {
		return false
	}
	fn := b.t.callee(c)
	if s, ok := o.Type().Underlying().(*types.Slice); !ok || isFloat(s.Elem()) {
		return false // 0 and -0 are equal
	}
	return fn != nil && slices.Contains([]string{"sort.Strings", "sort.Ints", "slices.Sort"}, fn.FullName())
}

// holdsReference tells if a value of type ty can have an address or an interface in it.
func holdsReference(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) {
		switch u := ty.Underlying().(type) {
		case *types.Pointer, *types.Map, *types.Slice, *types.Chan, *types.Signature, *types.Interface:
			found = true
		case *types.Basic:
			found = found || u.Kind() == types.UnsafePointer
		}
	})
	return found
}

// dropsResults tells if the body does not use the results of the call c.
func (b *bodyFlow) dropsResults(c *ast.CallExpr) bool {
	switch p := b.outer(c).(type) {
	case *ast.ExprStmt, *ast.DeferStmt:
		return true
	case *ast.AssignStmt:
		return !slices.ContainsFunc(p.Lhs, func(l ast.Expr) bool {
			id, ok := ast.Unparen(l).(*ast.Ident)
			return !ok || id.Name != "_"
		})
	}
	return false
}

// printsAddress tells if the call c of a function of fmt can print an address: with the verb
// %p, or a pointer, a channel or a function inside a value. The model has no address, so two
// arguments that are equal in the model can print two texts, also if they are from the caller
// (issue #1956).
func (b *bodyFlow) printsAddress(c *ast.CallExpr) bool {
	t := b.t
	fn := t.callee(c)
	format := -1
	if strings.HasSuffix(fn.Name(), "f") {
		format = fn.Signature().Params().Len() - 2
	}
	for i, a := range c.Args {
		tv := t.info.Types[a]
		if tv.Value != nil {
			if strings.Contains(tv.Value.ExactString(), "%") && strings.Contains(tv.Value.ExactString(), "p") && verbP(tv.Value.ExactString()) {
				return true
			}
			continue
		}
		how := addressPrint{t: t, text: true}
		if format >= 0 && i > format {
			v, ok := t.verbOfArg(c, fn, a)
			if ok && v.verb == 'T' {
				continue
			}
			// %w of a value that is not an error is a wrong verb: fmt prints the value, with no method.
			wraps := fn.Name() == "Errorf" && types.Implements(tv.Type, errorIface())
			how.text = !c.Ellipsis.IsValid() && ok && (v.printsText(wraps) || strings.ContainsRune("xX", v.verb) && !strings.Contains(v.flags, "#"))
			if t.info.Types[c.Args[format]].Value == nil {
				switch tv.Type.Underlying().(type) {
				case *types.Pointer, *types.Slice, *types.Map:
					return true // the format can have a %p
				}
			}
		}
		if r, ok := tv.Type.(*types.Tuple); ok { // fmt.Sprint(f())
			for v := range r.Variables() {
				if how.top(v.Type()) {
					return true
				}
			}
		} else if how.top(tv.Type) {
			return true
		}
	}
	return false
}

// addressPrint tells if fmt can print an address for a value of a type.
type addressPrint struct {
	t    *translator
	text bool // the verb prints the text of a String or an Error method
	seen map[addressPart]bool
}

// addressPart is a type for which addressPrint.in has an answer, or is at work.
type addressPart struct {
	ty     types.Type
	hidden bool
}

// top is in for an argument: for a pointer to a struct, fmt prints &{…}.
func (p *addressPrint) top(ty types.Type) bool {
	if ptr, ok := ty.Underlying().(*types.Pointer); ok && !p.hasText(ty) {
		switch ptr.Elem().Underlying().(type) {
		case *types.Struct, *types.Array, *types.Slice, *types.Map:
			ty = ptr.Elem()
			return p.parts(ty, false)
		}
	}
	return p.in(ty, false)
}

// hasText tells if fmt prints the text that a method of ty gives. It prints what a
// reflect.Value holds, not the text of its String, and a fmt.Stringer can hold one.
func (p *addressPrint) hasText(ty types.Type) bool {
	if types.TypeString(ty, nil) == "reflect.Value" || types.IsInterface(ty) && !isError(ty) {
		return false
	}
	return p.text && (isError(ty) || p.t.hasTextMethod(ty))
}

// in tells if fmt can print an address for a value of type ty inside an argument. hidden: the
// value is in a field that is not exported, so fmt calls no method of it.
func (p *addressPrint) in(ty types.Type, hidden bool) bool {
	if isTypeParam(ty) {
		return true
	}
	return (hidden || !p.hasText(ty)) && p.parts(ty, hidden)
}

// parts is in without the methods of ty itself.
func (p *addressPrint) parts(ty types.Type, hidden bool) bool {
	if p.seen[addressPart{ty, hidden}] {
		return false
	}
	if p.seen == nil {
		p.seen = map[addressPart]bool{}
	}
	p.seen[addressPart{ty, hidden}] = true
	switch u := ty.Underlying().(type) {
	case *types.Pointer, *types.Chan, *types.Signature, *types.Interface:
		return true
	case *types.Basic:
		return u.Kind() == types.UnsafePointer
	case *types.Slice:
		return p.in(u.Elem(), hidden)
	case *types.Array:
		return p.in(u.Elem(), hidden)
	case *types.Map:
		return holdsAddress(u.Key()) || p.in(u.Key(), hidden) || p.in(u.Elem(), hidden) // fmt sorts the keys by address
	case *types.Struct:
		for f := range u.Fields() {
			if p.in(f.Type(), hidden || !f.Exported()) {
				return true
			}
		}
	}
	return false
}

// inParam tells if e is a parameter or a part of one, and the body gives the
// parameter itself no other value.
func (b *bodyFlow) inParam(e ast.Expr) bool {
	v, ok := b.t.rootObj(e).(*types.Var)
	return ok && slices.Contains(allParams(b.t.funcObj(b.fd).Type().(*types.Signature)), v) && !slices.ContainsFunc(b.uses[v], b.assigned)
}

// verbP tells if a format has the verb %p, also with flags.
func verbP(s string) bool {
	for i := 0; i < len(s); i++ {
		if s[i] != '%' {
			continue
		}
		for i++; i < len(s) && strings.IndexByte("+-# 0123456789.*[]", s[i]) >= 0; i++ {
		}
		if i < len(s) && s[i] == 'p' {
			return true
		}
	}
	return false
}

// holdsAny tells if a value of type ty has an interface that is not an error.
func (t *translator) holdsAny(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) { found = found || isTypeParam(ty) || types.IsInterface(ty) && !isError(ty) })
	return found
}

// isStateful tells if a value of type ty can have an interface of the
// standard library, or a pointer to a type of another module or of the
// library, whose methods can give another result at each call: an io.Reader,
// a *sql.DB. The model of such a value does not change.
func isStateful(t *translator, ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) {
		if neverWritten(ty) || isFixed(ty) || isContext(ty) || isError(ty) {
			return
		}
		elem := ty
		p, isPtr := ty.Underlying().(*types.Pointer)
		if isPtr {
			elem = types.Unalias(p.Elem())
		}
		n, ok := elem.(*types.Named)
		if !ok || n.Obj().Pkg() == nil || n.Obj().Pkg() == t.pkg || t.isDep(n.Obj().Pkg()) {
			return
		}
		path := n.Obj().Pkg().Path()
		_, pure := sameStd[path]
		switch {
		case types.IsInterface(elem):
			found = found || !slices.Contains([]string{"fmt", "sort", "hash", "reflect", "container/heap", "cmp", "encoding", "encoding/json"}, path)
		case isPtr:
			found = found || !pure && path != "time"
		}
	})
	return found
}

// requiresLen tells if a //lean:requires line of the function has the condition n <= len(s), for
// a parameter n, and s, a parameter or a field of one, that the body does not change.
func (b *bodyFlow) requiresLen(s, n ast.Expr) bool {
	t := b.t
	if b.fd.Doc == nil {
		return false
	}
	isParam := func(e ast.Expr) *types.Var {
		id, ok := ast.Unparen(e).(*ast.Ident)
		if !ok {
			return nil
		}
		v, _ := t.info.Uses[id].(*types.Var)
		if v == nil || !slices.Contains(allParams(t.funcObj(b.fd).Signature()), v) || slices.ContainsFunc(b.uses[v], b.assigned) {
			return nil
		}
		return v
	}
	if isParam(n) == nil {
		return false
	}
	if sel, ok := ast.Unparen(s).(*ast.SelectorExpr); ok {
		// The body uses the parameter only for its fields, and does not assign this one.
		v, field := isParam(sel.X), t.info.Uses[sel.Sel]
		if v == nil {
			return false
		}
		for _, id := range b.uses[v] {
			use, ok := b.outer(id).(*ast.SelectorExpr)
			if !ok || t.info.Selections[use] == nil || t.info.Selections[use].Kind() != types.FieldVal {
				return false
			}
			if t.info.Uses[use.Sel] == field && b.setsPlace(use) {
				return false
			}
		}
	} else if isParam(s) == nil {
		return false
	}
	small, big := types.ExprString(ast.Unparen(n)), "len("+types.ExprString(ast.Unparen(s))+")"
	var says func(c ast.Expr) bool
	says = func(c ast.Expr) bool {
		x, ok := ast.Unparen(c).(*ast.BinaryExpr)
		if !ok {
			return false
		}
		l, r := types.ExprString(ast.Unparen(x.X)), types.ExprString(ast.Unparen(x.Y))
		switch x.Op {
		case token.LAND:
			return says(x.X) || says(x.Y)
		case token.LEQ:
			return l == small && r == big
		case token.GEQ:
			return l == big && r == small
		}
		return false
	}
	for _, c := range b.fd.Doc.List {
		if kind, text, ok := cutDirective(c); ok && kind == "requires" {
			if e, err := parser.ParseExpr(text); err == nil && says(e) {
				return true
			}
		}
	}
	return false
}

// pastValue tells if the body can read with unsafe outside of a value whose address the parameter
// p has in it: at an offset that is not in the type of the pointer that the code starts from, or
// that go2lean does not know. The elements of a slice and the bytes of a string are one value.
func (b *bodyFlow) pastValue(p *types.Var) bool {
	if !holdsPointer(p.Type()) || b.fd.Body == nil {
		return false
	}
	if b.past == nil {
		b.past = &pastReads{params: map[types.Object]bool{}}
		b.findPast()
	}
	return b.past.any || b.past.params[p]
}

// pastReads has the parameters of which pastValue is true. With any it is each one that can have
// a pointer in it: go2lean does not know where the pointer of the read comes from.
type pastReads struct {
	params map[types.Object]bool
	any    bool
}

func (b *bodyFlow) findPast() {
	t := b.t
	reads := func(e ast.Expr, to types.Type, n int64) { // n values of type to, or -1 if n is not known
		if b.sources == nil {
			b.sources = t.valueSources(b.fd)
		}
		if b.intoElems(e, map[types.Object]bool{}) {
			return
		}
		inside := func(m memPlace) bool {
			switch {
			case m.ty == nil || m.mod != 0 || m.off < 0 || n < 0:
				return false
			case sizeUnknown(m.ty) || sizeUnknown(to):
				return m.off == 0 && n <= 1 && types.Identical(m.ty, to)
			}
			return m.off+n*layoutSizes.Sizeof(to) <= layoutSizes.Sizeof(m.ty)
		}
		if slices.ContainsFunc(t.placesOf(e, b.sources), func(m memPlace) bool { return !inside(m) }) {
			b.pastFrom(e, map[types.Object]bool{})
		}
	}
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		switch {
		case t.info.Types[c.Fun].IsType() && isUnsafePointer(t.typeOf(c.Args[0])):
			if b.onlySets(c) {
				return true // *(*int)(p) = 5
			}
			if to, ok := t.typeOf(c).Underlying().(*types.Pointer); ok {
				reads(c.Args[0], to.Elem(), 1)
			} else if isTypeParam(t.typeOf(c)) {
				reads(c.Args[0], t.typeOf(c), -1)
			}
		case t.isUnsafeCall(c, "Slice"), t.isUnsafeCall(c, "String"):
			n := int64(-1)
			if v := t.info.Types[c.Args[1]].Value; v != nil {
				if k, ok := constant.Int64Val(constant.ToInt(v)); ok {
					n = k
				}
			}
			if el, ok := t.typeOf(c.Args[0]).Underlying().(*types.Pointer); ok {
				reads(c.Args[0], el.Elem(), n)
			} else {
				reads(c.Args[0], t.typeOf(c.Args[0]), -1)
			}
		}
		return true
	})
}

// onlySets tells if the code only writes a value through the pointer e. The write counts as one
// (usedWrite).
func (b *bodyFlow) onlySets(e ast.Expr) bool {
	star, ok := b.outer(e).(*ast.StarExpr)
	if !ok {
		return false
	}
	as, ok := b.outer(star).(*ast.AssignStmt)
	return ok && as.Tok == token.ASSIGN && slices.ContainsFunc(as.Lhs, func(l ast.Expr) bool { return ast.Unparen(l) == ast.Expr(star) })
}

// intoElems tells if the pointer e, or the number e of one, points into the elements of a slice
// or the bytes of a string.
func (b *bodyFlow) intoElems(e ast.Expr, seen map[types.Object]bool) bool {
	t := b.t
	switch x := ast.Unparen(e).(type) {
	case *ast.UnaryExpr:
		if x.Op != token.AND {
			return false
		}
		for at := ast.Unparen(x.X); ; {
			switch y := at.(type) {
			case *ast.IndexExpr:
				switch t.typeOf(y.X).Underlying().(type) {
				case *types.Slice:
					return true
				case *types.Array:
					at = ast.Unparen(y.X)
					continue
				}
			case *ast.SelectorExpr:
				if s := t.info.Selections[y]; s != nil && !s.Indirect() {
					at = ast.Unparen(y.X)
					continue
				}
			}
			return false
		}
	case *ast.CallExpr:
		if t.isUnsafeCall(x, "SliceData") || t.isUnsafeCall(x, "StringData") {
			return true
		}
		return (t.isUnsafeCall(x, "Add") || t.info.Types[x.Fun].IsType()) && b.intoElems(x.Args[0], seen)
	case *ast.BinaryExpr:
		return b.intoElems(x.X, seen) || b.intoElems(x.Y, seen)
	case *ast.Ident:
		o := t.info.Uses[x]
		if seen[o] {
			return true // the other values answer for it
		}
		seen[o] = true
		vs := b.sources[o]
		return len(vs) > 0 && !slices.ContainsFunc(vs, func(v ast.Expr) bool { return v == nil || !b.intoElems(v, seen) })
	}
	return false
}

// pastFrom adds the parameters that the value e can come from to b.past.
func (b *bodyFlow) pastFrom(e ast.Expr, seen map[types.Object]bool) {
	t := b.t
	ast.Inspect(e, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		v, ok := t.info.Uses[id].(*types.Var)
		if !ok || v.IsField() || seen[v] || !holdsPointer(v.Type()) && !isUintptr(v.Type()) {
			return true
		}
		seen[v] = true
		param := slices.Contains(allParams(t.funcObj(b.fd).Signature()), v)
		if param {
			b.past.params[v] = true
		}
		vs := b.sources[v]
		b.past.any = b.past.any || !param && len(vs) == 0 // var h struct{ p *int }; h.p = q
		for _, x := range vs {
			if x != nil {
				b.pastFrom(x, seen)
			} else if !param {
				b.past.any = true
			}
		}
		return true
	})
}

// holdsPointer tells if a value of type ty can have in it the address of a variable or a field
// that other code has. The underlying type of a type parameter is an interface.
func holdsPointer(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) {
		if isHeapPtr(ty) {
			return
		}
		switch ty.Underlying().(type) {
		case *types.Pointer, *types.Interface, *types.Signature:
			found = true
		}
		found = found || isUnsafePointer(ty)
	})
	return found
}

// showsCap tells if the trusted function fn can show the capacity of a slice that it gets
// (usedCap), or what is next to a value whose address it gets (usedPast).
func (t *translator) showsCap(fn *types.Func) (shows bool) {
	for i := range allParams(fn.Signature()) {
		shows = shows || t.paramUse(fn, i)&(usedCap|usedPast) != 0
	}
	return shows
}

// unseenInputs gives the trusted functions that read an input that findInputs
// does not see. A function that gives nothing back, does not change the
// state and cannot panic is not one: there is nothing to equate. A caller that
// recovers can see a panic (issue #1898).
func (t *translator) unseenInputs(funcs []*ast.FuncDecl) map[*types.Func]bool {
	out := map[*types.Func]bool{}
	for _, fd := range funcs {
		u := t.trustedState(fd)
		if u == nil {
			continue
		}
		fn := t.funcObj(fd)
		if fn.Type().(*types.Signature).Results().Len() == 0 && len(t.inout[fn]) == 0 && !u.writes() && !docHas(fd.Doc, "//lean:may_panic") && !docHas(fd.Doc, "//lean:on_panic") {
			continue
		}
		input := u.input
		b := t.newBodyFlow(fd)
		for _, p := range allParams(fn.Type().(*types.Signature)) {
			input = input || len(b.uses[p]) > 0 && isStateful(t, p.Type())
		}
		if input || t.showsCap(fn) || u.uses && t.outsideUses[fn].runsArg {
			out[fn] = true
		}
	}
	return out
}
