package translate

import (
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// Values of the program that the text of a value of the standard library has (issue #826).
//
// The String of a context prints the key of a context.WithValue, the String of a
// reflect.Value prints the value, and the Error of a *net.OpError calls the String of its
// Addr. These methods are not code of the program, but they run code of it. fmtReach follows
// the fields that fmt sees; this file gives it the ones that these methods see.

// stdAny are the types of the standard library that can hold a value of any type, and whose
// text or whose fields print it, each with all its methods: a value of an interface with
// some of these methods can be one.
var stdAny = [][]string{
	{"Addr", "Bool", "Bytes", "Call", "CallSlice", "CanAddr", "CanConvert", "CanInt", "CanInterface", "CanSet", "CanUint", "Cap", "Elem", "Equal", "Field",
		"Float", "Index", "Int", "Interface", "IsNil", "IsValid", "IsZero", "Iter", "Kind", "Len", "MapKeys", "Method", "NumField", "NumMethod", "Pointer", "Seq",
		"Seq2", "Set", "Slice", "String", "Type", "Uint", "UnsafePointer"}, // reflect.Value
	{"Deadline", "Done", "Err", "String", "Value"},                               // a context
	{"Add", "AddFloat", "Delete", "Do", "Get", "Init", "Set", "String", "Value"}, // expvar.Map, expvar.Func
	{"Scan", "Value"}, // sql.Null
	{"Any", "Bool", "Duration", "Equal", "Float64", "Group", "Int64", "Kind", "LogValuer", "Resolve", "String", "Time", "Uint64"}, // slog.Value, slog.Attr
	{"Do", "Len", "Link", "Move", "Next", "Prev", "Unlink"},                                                                       // ring.Ring, list.Element
}

var (
	anyIface = types.NewInterfaceType(nil, nil)
	// addrIface is net.Addr, also for a package that does not import net.
	addrIface = func() *types.Interface {
		text := types.NewSignatureType(nil, nil, nil, nil, types.NewTuple(types.NewVar(token.NoPos, nil, "", types.Typ[types.String])), false)
		return types.NewInterfaceType([]*types.Func{types.NewFunc(token.NoPos, nil, "Network", text), types.NewFunc(token.NoPos, nil, "String", text)}, nil).Complete()
	}()
)

// stdHeld gives the interfaces that hold the values that the text of a value of ty has, if
// ty is a type of the standard library with a String or an Error, or a pointer to one.
func (t *translator) stdHeld(ty types.Type) (out []*types.Interface) {
	n, ok := ty.(*types.Named)
	if p, isPtr := ty.(*types.Pointer); isPtr {
		n, ok = types.Unalias(p.Elem()).(*types.Named)
	}
	if !ok || n.Obj().Pkg() == nil || !isStdPath(n.Obj().Pkg().Path()) || types.IsInterface(n) {
		return nil
	}
	if t.hasTextMethod(types.NewPointer(n)) {
		typesIn(n, func(ty types.Type) {
			if isUnsafePointer(ty) {
				out = append(out, anyIface) // a reflect.Value, or the sync.Map of an expvar.Map
			} else if u, ok := ty.Underlying().(*types.Interface); ok {
				out = append(out, u)
			}
		})
	}
	return out
}

// stdRuns tells if ty is a function type of the standard library whose String calls the
// function: expvar.Func. fmtHook does not know what the function does.
func (t *translator) stdRuns(ty types.Type) bool {
	n, ok := ty.(*types.Named)
	if !ok || n.Obj().Pkg() == nil || !isStdPath(n.Obj().Pkg().Path()) {
		return false
	}
	_, ok = n.Underlying().(*types.Signature)
	return ok && t.hasTextMethod(n)
}

// stdInside gives the interfaces that hold the values that a value of the standard library
// in the interface u can print. Outside the String and Error methods of the program, only an
// error counts: go2lean refuses a //lean:trusted function that can give another interface a
// value that its model does not have.
func (t *translator) stdInside(u *types.Interface) []*types.Interface {
	names := strings.Split(t.ifaceKey(u), ",")
	in := func(all []string) bool {
		return !slices.ContainsFunc(names, func(n string) bool { return !slices.Contains(all, n) })
	}
	switch {
	case u.NumMethods() == 0:
		return nil // each type of the program counts
	case in([]string{"Error", "Temporary", "Timeout", "Unwrap"}):
		return []*types.Interface{addrIface} // *net.OpError
	case len(t.fmtStack) > 0 && slices.ContainsFunc(stdAny, in):
		return []*types.Interface{anyIface}
	}
	return nil
}

// stdErrorHook gives a String of the program that is not pure and that the Error of an error
// of the standard library can call, or "".
func (t *translator) stdErrorHook() (hook string, holder types.Type) {
	t.fmtReachInterface(addrIface, false, t.hookWalk(false, map[types.Type]bool{}, &hook, &holder))
	return hook, holder
}

// stdErrorEffect gives why a call of the Error of an error of the standard library can have
// an effect that the model drops (errorCallEffect), or "".
func (t *translator) stdErrorEffect() string {
	if hook, holder := t.stdErrorHook(); hook != "" {
		return types.TypeString(holder, t.qualifier) + ": " + t.found(hook, holder).why
	}
	for _, m := range t.implementers(addrIface, false) {
		if name, why := t.textPanic(m.ty); name == "String" {
			return types.TypeString(m.ty, t.qualifier) + ": " + why
		}
	}
	for _, d := range t.depImplementers(addrIface) {
		if d.l.panic.name == "String" {
			return types.TypeString(d.l.ty, t.qualifier) + ": " + d.l.panic.why
		}
	}
	return ""
}
