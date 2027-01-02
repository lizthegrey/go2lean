package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strconv"
	"strings"
)

// Values of type any, and type assertions and type switches on any and
// error.
//
// The model of `any` is the type `GoAny` of the Lean library, one for all
// packages (issue #1618): a case for each basic type, a case `named` for a
// named type or a struct, with its import path, its name and its fields, and a
// case for an error (`err`). lean/Go2Lean/Any.lean has the rule: one form for
// each dynamic type. `T.anyForm` is the form of the type T (anyForm). A value of an error type of the package is
// an `err`, as it is for an `error`, so that `x.(error)` and `x.(MyErr)` agree
// for a value that came from an `error`. A nil `any` is `nil`.
//
// A type assertion, and each case of a type switch, is a probe: an Option
// that has the value if the dynamic type is the type of the case.

// typeString is types.TypeString, but writes any for the interface that
// types.Unalias gives for any, as go/types did before Go 1.27 (CL 736441), so
// a message reads the same with each Go.
func typeString(ty types.Type, q types.Qualifier) string {
	if ty == types.Universe.Lookup("any").Type().Underlying() {
		return "any"
	}
	return types.TypeString(ty, q)
}

// isAny tells if a type uses GoAny. driver.Value is a defined empty
// interface, with the same assignments and dynamic values as any.
func isAny(ty types.Type) bool {
	switch ty := types.Unalias(ty).(type) {
	case *types.Interface:
		return ty.Empty()
	case *types.Named:
		path, name, _ := sysNamed(ty)
		return path == "database/sql/driver" && name == "Value"
	}
	return false
}

// anyBasic gives the case of GoAny of a basic type.
var anyBasic = map[types.BasicKind]string{
	types.Bool: "bool", types.Int: "int", types.Int8: "int8", types.Int16: "int16",
	types.Int32: "int32", types.Int64: "int64", types.Uint: "uint", types.Uint8: "uint8",
	types.Uint16: "uint16", types.Uint32: "uint32", types.Uint64: "uint64",
	types.Uintptr: "uintptr", types.String: "string", types.Float64: "float64", types.Float32: "float32",
}

// anyBasicOrder is the order of the cases of GoAny of the basic types.
var anyBasicOrder = []types.BasicKind{types.Bool, types.Int, types.Int8, types.Int16, types.Int32,
	types.Int64, types.Uint, types.Uint8, types.Uint16, types.Uint32, types.Uint64, types.Uintptr, types.String, types.Float64, types.Float32}

// anyCtor gives the case of GoAny for the dynamic type ty, and false if the
// model has none.
func (t *translator) anyCtor(ty types.Type) (string, bool) {
	ty = types.Unalias(ty)
	switch ty := ty.(type) {
	case *types.Basic:
		if ty.Info()&types.IsUntyped != 0 {
			ty = types.Default(ty).(*types.Basic)
		}
		c, ok := anyBasic[ty.Kind()]
		return c, ok
	case *types.Slice:
		// The list of a slice has no element type, so an empty []int would be a []string too: the
		// name has it. The element is a basic type, or a time.Duration.
		if name, f := anyElemForm(ty.Elem()); f != "" {
			return fmt.Sprintf("(AnyForm.named %q (AnyForm.slice %s))", "[]"+name, f), true
		}
	case *types.Named:
		if f := anyDuration(ty); f != "" {
			return f, true
		}
		if ty.Obj().Pkg() != t.pkg && !t.isDep(ty.Obj().Pkg()) {
			return "", false
		}
		if form, why := t.anyForm(ty); why == "" {
			return form, true
		}
	}
	return "", false
}

// anyDuration gives the form of time.Duration, and "" for another type. Its name has the
// path of its package, as that of each named type.
func anyDuration(ty types.Type) string {
	if path, name, _ := sysNamed(ty); path == "time" && name == "Duration" {
		return `(AnyForm.named "time.Duration" AnyForm.int64)`
	}
	return ""
}

// anyElemForm gives the name and the form of the elements of a slice that an any can hold as
// itself, or "". The name is that of the kind: []byte and []uint8 are one type.
func anyElemForm(ty types.Type) (name, form string) {
	if b, ok := types.Unalias(ty).(*types.Basic); ok {
		return types.Typ[b.Kind()].Name(), anyBasicForm(b)
	}
	return "time.Duration", anyDuration(ty)
}

// anyBasicForm gives the form of a basic type, which is also that of a field.
func anyBasicForm(b *types.Basic) string {
	if c, ok := anyBasic[b.Kind()]; ok {
		return "AnyForm." + c
	}
	return ""
}

// anyForm gives the Lean term of type AnyForm for the values of ty in an any, as
// the value itself or as a field or an element, or why there is none. It depends
// only on the Go type: Lean does not tell `type Kind int` from int. It writes the
// definitions that the term needs (anyForms).
func (t *translator) anyForm(ty types.Type) (term, why string) {
	switch ty := types.Unalias(ty).(type) {
	case *types.Interface:
		if isAny(ty) {
			return "AnyForm.any", ""
		}
	case *types.Basic:
		if f := anyBasicForm(ty); f != "" {
			return f, ""
		}
	case *types.Slice:
		return t.anyFormOf("AnyForm.slice", ty.Elem())
	case *types.Array:
		return t.anyFormOf("AnyForm.slice", ty.Elem())
	case *types.Pointer:
		if isHeapPtr(ty) {
			return "", "a pointer to a //lean:heap type"
		}
		if types.Implements(ty, errorIface()) {
			return "", "a pointer to an error type"
		}
		return t.anyFormOf("AnyForm.ptr", ty.Elem())
	case *types.Named:
		if isError(ty) {
			return "AnyForm.error", ""
		}
		if isAny(ty) {
			return "AnyForm.any", ""
		}
		return t.anyNamedForm(ty)
	}
	return "", types.TypeString(ty, t.qualifier)
}

// anyFormOf gives the form of a type made from elem.
func (t *translator) anyFormOf(what string, elem types.Type) (term, why string) {
	f, why := t.anyForm(elem)
	if why != "" {
		return "", why
	}
	return "(" + what + " " + f + ")", ""
}

// anyNamedForm is anyForm for a named type of the program. The definition is in
// this package also for a type of another package: the two are equal, as the form
// is made of the name and the fields.
func (t *translator) anyNamedForm(ty *types.Named) (term, why string) {
	// The package can have no any in its own code: dep.Give().(dep.P).
	t.usesAny = true
	tn := ty.Obj()
	if d, ok := t.anyForms[tn]; ok {
		return d.name, d.why
	}
	if t.anyForms == nil {
		t.anyForms = map[*types.TypeName]anyFormDef{}
	}
	d := anyFormDef{why: types.TypeString(ty, t.qualifier) + ", which contains itself"}
	t.anyForms[tn] = d
	name, text, why := t.makeAnyForm(ty)
	t.anyForms[tn] = anyFormDef{name, why}
	if why == "" {
		t.anyFormText += text
	}
	return name, why
}

// anyID gives the name of a named type in an any: the import path of its package, not
// the name of the package, and its name. It is the same in each package that names it.
func (t *translator) anyID(tn *types.TypeName) string {
	if tn.Pkg() == t.pkg {
		return t.sentinelID(tn)
	}
	return tn.Pkg().Path() + "." + tn.Name()
}

// anyFormDef is the definition of the form of a named type: its Lean name, or why
// it has none.
type anyFormDef struct{ name, why string }

func (t *translator) makeAnyForm(ty *types.Named) (name, text, why string) {
	tn := ty.Obj()
	shown := types.TypeString(ty, t.qualifier)
	switch {
	case tn.Pkg() != t.pkg && !t.isDep(tn.Pkg()):
		return "", "", shown
	case ty.TypeParams().Len() > 0:
		return "", "", shown + ", a generic type"
	case tn.Parent() != tn.Pkg().Scope():
		return "", "", shown + ", a type that a function declares"
	case types.Implements(ty, errorIface()):
		// Its form is that of an error (GoAny.err), and never a named one.
		return "", "", shown + ", an error type"
	case heapNamed(ty) != nil:
		return "", "", shown + ", a //lean:heap type"
	}
	name = leanName(tn.Name()) + ".anyForm"
	if tn.Pkg() != t.pkg {
		// The path of the module stays in the name: x_y.T and x/y.T are two types.
		name = "anyForm'." + strings.TrimPrefix(t.depModule(tn.Pkg()), "_root_.") + "." + leanName(tn.Name())
	}
	lt := t.leanType(ty, nil)
	id := t.anyID(tn)
	head := fmt.Sprintf("\n/-- The form of `%s` in an `any`. -/\n@[simp, go_simp] def %s : AnyForm %s", tn.Name(), name, lt)
	st, ok := ty.Underlying().(*types.Struct)
	if !ok {
		if !plainNamed(ty) {
			return "", "", shown
		}
		f, why := t.anyForm(ty.Underlying())
		if why != "" {
			return "", "", why
		}
		return name, fmt.Sprintf("%s := .named %q %s\n", head, id, f), ""
	}
	var to, pats, inits []string
	for i := range st.NumFields() {
		fl := st.Field(i)
		f, why := t.anyForm(fl.Type())
		if why != "" {
			return "", "", why
		}
		fn := leanField(fl.Name())
		to = append(to, f+".to x."+fn)
		pats = append(pats, fmt.Sprintf("f%d", i))
		inits = append(inits, fmt.Sprintf("%s := ← %s.of f%d", fn, f, i))
	}
	var b strings.Builder
	b.WriteString(head + " where\n")
	fmt.Fprintf(&b, "  to x := .named %q [%s]\n", id, strings.Join(to, ", "))
	fmt.Fprintf(&b, "  of\n    | .named n [%s] => if n = %q then do return { %s } else none\n    | _ => none\n", strings.Join(pats, ", "), id, strings.Join(inits, ", "))
	b.WriteString("  of_to x := by simp only [AnyForm.of_to, _root_.ite_true]; rfl\n")
	return name, b.String(), ""
}

func errorIface() *types.Interface {
	return types.Universe.Lookup("error").Type().Underlying().(*types.Interface)
}

// anyCases gives the cases of GoAny that have a value: the basic types, the
// named types and the struct types of the package.
func (t *translator) anyCases(structs []*types.TypeName, named []*types.TypeName) []AnyCase {
	var out []AnyCase
	for _, k := range anyBasicOrder {
		out = append(out, AnyCase{Ctor: anyBasic[k], Type: types.Typ[k]})
	}
	for _, tn := range append(append([]*types.TypeName{}, named...), structs...) {
		if c, ok := t.anyCtor(tn.Type()); ok {
			out = append(out, AnyCase{c, tn.Type(), t.anyID(tn)})
		}
	}
	return out
}

// anyDecl gives the forms of the types that this package can put in an any
// (anyForm), if it uses `any`.
func (t *translator) anyDecl(structs []*types.TypeName, named []*types.TypeName) string {
	if !t.usesAny {
		return ""
	}
	t.anyCases(structs, named)
	return t.anyFormText
}

// toAny translates a value that is converted to any.
func (f *funcCtx) toAny(e ast.Expr) string {
	t := f.t
	t.usesAny = true
	tv := t.info.Types[e]
	from := tv.Type
	switch {
	case isNil(t.info, e):
		return "GoAny.nil"
	case from == nil:
		return t.unsupported(e, "this value as an any")
	case isAny(from):
		return f.value(e)
	case !f.anyKeepsNoMemory(e, from):
		return "sorry"
	case isError(from):
		return "(GoAny.ofError " + f.value(e) + ")"
	}
	if ref, ok := t.errRefOf(from); ok && ref.tn != nil {
		return "(GoAny.ofError " + f.toError(e, from) + ")"
	}
	if c, ok := t.anyCtor(from); ok {
		return "(" + anyTo(c) + " " + atom(f.value(e)) + ")"
	}
	if named, ok := types.Unalias(from).(*types.Named); ok && (named.Obj().Pkg() == t.pkg || t.isDep(named.Obj().Pkg())) {
		if _, why := t.anyForm(named); why != "" && why != types.TypeString(named, t.qualifier) {
			return t.unsupportedFix(e, "a value of a type that has no form in an any",
				"a value of type "+types.TypeString(from, t.qualifier)+" as an any: the type is or has in it "+why+", which has no form in an any",
				"Give the any a type without it, or a basic type.")
		}
	}
	return t.unsupported(e, "a value of type "+types.TypeString(from, t.qualifier)+" as an any (go2lean has basic types, errors, structs, and named types that are not functions and have no Error method)")
}

// anyTo gives the function that puts a value of the case c (anyCtor) in an any, and
// anyAssert the Option of the value of the case that the any x has.
func anyTo(c string) string {
	if strings.Contains(c, "nyForm") {
		return c + ".to"
	}
	return "GoAny." + c
}

func anyAssert(c, x string) string {
	if strings.Contains(c, "nyForm") {
		return "(" + c + ".of " + x + ")"
	}
	return fmt.Sprintf("(match %s with | .%s v => some v | _ => none)", x, c)
}

// A probe is the test of a type assertion or a case of a type switch: the Lean
// term of type Option V that is some if the dynamic type is the asserted
// type. If wrap, the value of the Go expression is some v (a pointer or an
// error), and not v.
type probe struct {
	s    string
	wrap bool
	ok   bool
	// opaque: the target is an interface that the model has no type for
	// (fmt.Stringer), or one that an error of an unknown type can implement:
	// the probe is some x, and the value must not be used.
	opaque bool
}

// probeOf gives the probe for x.(T), where x has type any or error. noError
// tells that x does not hold an error.
func (f *funcCtx) probeOf(at ast.Node, x string, subject, target types.Type, noError, known bool) probe {
	t := f.t
	target = types.Unalias(target)
	switch {
	case isAny(subject) && !isAny(target) && !f.anyKeepsNoMemory(at, target), isAny(target) && !f.anyKeepsNoMemory(at, subject):
		return probe{}
	case isAny(subject):
		if isAny(target) {
			return probe{s: fmt.Sprintf("(match %s with | .nil => none | v => some v)", x), ok: true}
		}
		if isError(target) {
			return probe{s: "(GoAny.toError " + x + ")", wrap: true, ok: true}
		}
		if ref, ok := t.errRefOf(target); ok && ref.tn != nil {
			if !t.checkErrType(ref.tn, at) {
				return probe{}
			}
			return probe{s: fmt.Sprintf("(match %s with | .err e => %s %v e | _ => none)", x, ref.typedCall("Err.asType"), ref.ptr),
				wrap: ref.ptr, ok: true}
		}
		if c, ok := t.anyCtor(target); ok {
			return probe{s: anyAssert(c, x), ok: true}
		}
		if iface, ok := target.Underlying().(*types.Interface); ok {
			return f.ifaceProbe(at, x, target, iface, noError, known)
		}
		t.unsupported(at, "an assertion or a case of type "+types.TypeString(target, t.qualifier)+" on an any (go2lean has basic types, the error types of the package, structs, named types that are not functions and have no Error method, and interfaces)")
	case isError(subject):
		if isAny(target) {
			t.usesAny = true
			return probe{s: fmt.Sprintf("(Option.map GoAny.err %s)", x), ok: true}
		}
		if ref, ok := t.errRefOf(target); ok && ref.tn != nil {
			if !t.checkErrType(ref.tn, at) {
				return probe{}
			}
			return probe{s: fmt.Sprintf("(match %s with | some e => %s %v e | none => none)", x, ref.typedCall("Err.asType"), ref.ptr),
				wrap: ref.ptr, ok: true}
		}
		forms := "go2lean has the error types of the package, and pointers to them"
		if types.IsInterface(target) && !isError(target) {
			forms += ", and c, ok := err.(I) for an interface I that an error type of the package implements, where the function only calls methods of c"
		}
		t.unsupported(at, "an assertion or a case of type "+types.TypeString(target, t.qualifier)+" on an error ("+forms+")")
	}
	return probe{}
}

// errorMethods are the names of the methods of the dynamic types of the
// errors that the model makes, apart from the error types of the program and
// *exec.ExitError (exitErrorMethods):
// errors.New, fmt.Errorf, errors.Join, *strconv.NumError and the errors of
// the models of os, io, net/url and net/http (*fs.PathError,
// *os.SyscallError, syscall.Errno, *url.Error, *net.OpError). An interface
// with a method of another name is implemented by none of them. A new
// model of an error type with another method must add its name here.
var errorMethods = map[string]bool{"Error": true, "Unwrap": true, "Is": true, "As": true, "Timeout": true, "Temporary": true}

// exitErrorMethods are the methods of *exec.ExitError: its own Error, and
// those of the *os.ProcessState in it. They are here because the program
// need not import os/exec.
var exitErrorMethods = map[string]string{
	"Error": "func() string", "ExitCode": "func() int", "Exited": "func() bool", "Pid": "func() int",
	"String": "func() string", "Success": "func() bool", "Sys": "func() any", "SysUsage": "func() any",
	"SystemTime": "func() time.Duration", "UserTime": "func() time.Duration",
}

// exitErrorImplements tells if *exec.ExitError implements the interface.
func exitErrorImplements(iface *types.Interface) bool {
	for i := 0; i < iface.NumMethods(); i++ {
		m := iface.Method(i)
		sig := m.Type().(*types.Signature)
		// Without the names of the results, and with any for interface{}.
		plain := types.NewSignatureType(nil, nil, nil, sig.Params(), unnamed(sig.Results()), sig.Variadic())
		s := strings.ReplaceAll(types.TypeString(plain, nil), "interface{}", "any")
		if exitErrorMethods[m.Name()] != s {
			return false
		}
	}
	return true
}

// unnamed gives the results of a function without their names and aliases.
func unnamed(tup *types.Tuple) *types.Tuple {
	var vs []*types.Var
	for i := 0; i < tup.Len(); i++ {
		vs = append(vs, types.NewVar(0, nil, "", types.Unalias(tup.At(i).Type())))
	}
	return types.NewTuple(vs...)
}

// errImplements tells if an error in an any (the case err of GoAny) can
// implement the interface iface: "all" if each error does (iface has only
// Error() string), "some" if an error of a type that the package does not know
// can (#1071), and "" if the model cannot tell. For "some", no is the Lean list
// of the error types that do not implement it, and exit tells if
// *exec.ExitError does.
func (t *translator) errImplements(iface *types.Interface) (verdict, no string, exit bool) {
	verdict, yes, no, exit := t.errImplementers(iface)
	if yes != "" {
		return "", "", false
	}
	return verdict, no, exit
}

// errHas gives the function that tells if the type of an error implements iface. It
// gives false for ok if the model does not know that for an error of the standard
// library.
func (t *translator) errHas(iface *types.Interface) (has string, ok bool) {
	verdict, yes, no, exit := t.errImplementers(iface)
	switch verdict {
	case "all":
		return "(fun _ => true)", true
	case "":
		return "", false
	}
	if yes == "" {
		yes = "[]"
	}
	has = fmt.Sprintf("Err.has %s %s %q", yes, no, ifaceKey(iface))
	if exit {
		return "(fun e => (Err.asType Exec.ExitError true e).isSome || " + has + " e)", true
	}
	return "(" + has + ")", true
}

// errImplementers is errImplements, with the error types of the package that implement
// iface in yes, or "". An error type of another package of the program that does, and
// one that the model has no form for, are in no list: the model does not know them.
func (t *translator) errImplementers(iface *types.Interface) (verdict, yes, no string, exit bool) {
	if types.Implements(types.Universe.Lookup("error").Type(), iface) {
		return "all", "", "", false
	}
	other := false
	for i := 0; i < iface.NumMethods(); i++ {
		if !errorMethods[iface.Method(i).Name()] {
			other = true
		}
	}
	if !other {
		return "", "", "", false
	}
	// The error types of the models have no other method (errorMethods).
	known := []string{`("strconv.NumError", true)`, `("encoding/hex.InvalidByteError", false)`, `("net.ParseError", true)`}
	// The error types of the package and of the other packages of the
	// program.
	errI := errorIface()
	var impls []string
	found := false
	for _, p := range append([]*types.Package{t.pkg}, t.programImports()...) {
		scope := p.Scope()
		for _, n := range scope.Names() {
			tn, ok := scope.Lookup(n).(*types.TypeName)
			if !ok {
				continue
			}
			for ptr, ty := range []types.Type{tn.Type(), types.NewPointer(tn.Type())} {
				if !types.Implements(ty, errI) {
					continue
				}
				if types.Implements(ty, iface) {
					found = true
					if t.errTypeOf(ty) == tn {
						impls = append(impls, fmt.Sprintf("(%q, %t)", t.sentinelID(tn), ptr == 1))
					}
					continue
				}
				if t.errTypeOf(ty) == tn {
					known = append(known, fmt.Sprintf("(%q, %t)", t.sentinelID(tn), ptr == 1))
				}
			}
		}
	}
	exit = exitErrorImplements(iface)
	if !exit {
		known = append(known, `("os/exec.ExitError", true)`)
	}
	if found {
		yes = "[" + strings.Join(impls, ", ") + "]"
	}
	return "some", yes, "[" + strings.Join(known, ", ") + "]", exit
}

// ifaceKey is the name of an interface in the model: its methods, with the
// paths of the packages and without the names of the parameters. Two packages
// give the same name to the same methods.
func ifaceKey(iface *types.Interface) string {
	path := func(p *types.Package) string { return p.Path() }
	var ms []string
	for i := 0; i < iface.NumMethods(); i++ {
		m := iface.Method(i)
		sig := m.Type().(*types.Signature)
		plain := types.NewSignatureType(nil, nil, nil, unnamed(sig.Params()), unnamed(sig.Results()), sig.Variadic())
		ms = append(ms, m.Id()+strings.TrimPrefix(types.TypeString(plain, path), "func"))
	}
	return strings.Join(ms, "; ")
}

// ifaceProbe gives the probe of x.(I) on an any, for an interface I: the
// cases of GoAny whose type implements I. If x holds no error and I is an
// interface of the package, the value is the case of I. Else the model has no
// value for it, so the probe is opaque, some x: it has no type for another
// interface (fmt.Stringer, an interface literal), and an interface of the
// package has no case for an error of a type that the package does not know.
func (f *funcCtx) ifaceProbe(at ast.Node, x string, target types.Type, iface *types.Interface, noError, known bool) probe {
	t := f.t
	name := types.TypeString(target, t.qualifier)
	if hasTypeParam(target, map[types.Type]bool{}) {
		// The answer depends on the type argument, which the model of the
		// function does not have.
		t.unsupported(at, "an assertion or a case of type "+name+" on an any: the type depends on a type parameter")
		return probe{}
	}
	it := t.ifaceOf(target)
	if !noError || !known {
		it = nil
	}
	// Lean reads a call in x once, and only outside of the arms of the match.
	val, as := x, ""
	if strings.Contains(x, "←") {
		val = f.tmp("av")
		as = val + "@"
	}
	pat := func(p string) string {
		if as == "" {
			return "| " + p
		}
		return "| " + as + "(" + p + ")"
	}
	var arms []string
	// A named type that the package does not know can implement I too: another
	// package can give one (GoAny.dynImplements).
	var yes, not []string
	for _, c := range t.anyCases(t.anyStructs, t.anyNamed) {
		named, _ := c.Type.(*types.Named)
		if named == nil {
			if types.Implements(c.Type, iface) { // the empty interface
				arms = append(arms, fmt.Sprintf("%s => some %s", pat("."+c.Ctor+" _"), val))
			}
			continue
		}
		id := strconv.Quote(t.anyID(named.Obj()))
		if !types.Implements(c.Type, iface) {
			not = append(not, id)
			continue
		}
		yes = append(yes, id)
		if it == nil {
			continue
		}
		if _, isStruct := c.Type.Underlying().(*types.Struct); !isStruct {
			t.unsupported(at, "an assertion or a case of type "+name+" on an any: the type "+types.TypeString(c.Type, t.qualifier)+" implements it, and the interface has a case only for each struct type")
			return probe{}
		}
		arms = append(arms, fmt.Sprintf("| .named %s fs => (%s.of (.named %s fs)).map %s.%s", id, c.Ctor, id, leanName(it.Name()), leanName(named.Obj().Name())))
	}
	if it == nil {
		arms = append(arms, fmt.Sprintf("%s => if GoAny.implements [%s] [%s] %q n then some %s else none", pat(".named n _"), strings.Join(yes, ", "), strings.Join(not, ", "), ifaceKey(iface), val))
	}
	verdict, no, exit := "none", "", false
	if !noError {
		verdict, no, exit = t.errImplements(iface)
	}
	switch verdict {
	case "all":
		arms = append(arms, fmt.Sprintf("%s => some %s", pat(".err _"), val))
	case "some":
		cond := fmt.Sprintf("Err.implements %s %q e", no, ifaceKey(iface))
		if exit {
			cond = "(Err.asType Exec.ExitError true e).isSome || " + cond
		}
		arms = append(arms, fmt.Sprintf("%s => if %s then some %s else none", pat(".err e"), cond, val))
	case "":
		t.unsupported(at, "an assertion or a case of type "+name+" on an any: an error in the any can implement it, and the model does not know the dynamic type of an error")
		return probe{}
	}
	if len(arms) == 0 {
		// Lean cannot infer the type of none in a match with no other arm.
		ty := "GoAny"
		if it != nil {
			ty = t.leanType(target, at)
		}
		return probe{s: "(none : Option " + atom(ty) + ")", ok: true, opaque: it == nil}
	}
	arms = append(arms, "| _ => none")
	return probe{s: fmt.Sprintf("(match %s with %s)", x, strings.Join(arms, " ")), ok: true, opaque: it == nil}
}

// holdsNoError tells if e, an any, is a local variable that never holds an
// error: the function assigns only values of types that are known and are not
// errors to it, and does not take its address. known tells if each of them is also
// a type of this package or a basic type: ifaceProbe has no other type in its list,
// so it would say that a type of another package does not implement the interface.
func (f *funcCtx) holdsNoError(e ast.Expr) (noError, known bool) {
	t := f.t
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok || f.fd == nil || f.fd.Body == nil {
		return false, false
	}
	v, ok := t.info.Uses[id].(*types.Var)
	if !ok {
		return false, false
	}
	known = true
	is := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		return ok && (t.info.Uses[id] == v || t.info.Defs[id] == v)
	}
	var safe func(e ast.Expr) bool
	safe = func(e ast.Expr) bool {
		if isNil(t.info, e) {
			return true
		}
		if c, ok := ast.Unparen(e).(*ast.CallExpr); ok && len(c.Args) == 1 {
			if tv := t.info.Types[c.Fun]; tv.IsType() && isAny(tv.Type) {
				return safe(c.Args[0]) // any(S{})
			}
		}
		ty := t.info.Types[e].Type
		if n, ok := types.Unalias(ty).(*types.Named); ok && n.Obj().Pkg() != t.pkg {
			known = false
		}
		return ty != nil && !types.IsInterface(ty) && !types.Implements(ty, errorIface())
	}
	declared, good := false, true
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.ValueSpec:
			for i, id := range n.Names {
				if t.info.Defs[id] == v {
					declared = true
					good = good && (len(n.Values) == 0 || len(n.Values) == len(n.Names) && safe(n.Values[i]))
				}
			}
		case *ast.AssignStmt:
			for i, l := range n.Lhs {
				if is(l) {
					// x, y := 1, 2 only assigns to a parameter x.
					id, _ := ast.Unparen(l).(*ast.Ident)
					declared = declared || t.info.Defs[id] == v
					good = good && len(n.Lhs) == len(n.Rhs) && safe(n.Rhs[i])
				}
			}
		case *ast.RangeStmt:
			good = good && !(n.Key != nil && is(n.Key)) && !(n.Value != nil && is(n.Value))
		case *ast.UnaryExpr:
			good = good && !(n.Op == token.AND && is(n.X))
		}
		return good
	})
	return declared && good, declared && good && known
}

// opaqueUse reports a use of the value of an assertion to an interface that
// the model has no value for.
func (t *translator) opaqueUse(at ast.Node, target types.Type) {
	if t.ifaceOf(target) != nil {
		t.unsupported(at, "the value of an assertion to "+types.TypeString(target, t.qualifier)+" on an any that can hold a value of a type that the package does not know (an error, or a type of another package, which can implement the interface; the model has no value for it: use _, ok := x.(I), a case for each struct type, or a local variable that gets only values of this package)")
		return
	}
	t.unsupported(at, "the value of an assertion to "+types.TypeString(target, t.qualifier)+" (the model has a type only for the interfaces of the package; use _, ok := x.(I), or a case of a type switch whose value is not used)")
}

// usesObj tells if n uses obj.
func (t *translator) usesObj(n ast.Node, obj types.Object) bool {
	found := false
	ast.Inspect(n, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && t.info.Uses[id] == obj {
			found = true
		}
		return !found
	})
	return found
}

// dynSubject tells if a type assertion or a type switch is on any or on an
// error, which this file translates.
func (t *translator) dynSubject(ty types.Type) bool {
	return ty != nil && (isAny(ty) || isError(ty))
}

// assertExpr translates x.(T) on an any or an error: it panics if the dynamic
// type is not T.
func (f *funcCtx) assertExpr(e *ast.TypeAssertExpr) string {
	t := f.t
	subject := t.info.Types[e.X].Type
	noError, known := f.holdsNoError(e.X)
	p := f.probeOf(e, atom(f.value(e.X)), subject, t.info.Types[e.Type].Type, noError, known)
	if !p.ok {
		return "sorry"
	}
	if p.opaque {
		t.opaqueUse(e, t.info.Types[e.Type].Type)
		return "sorry"
	}
	// The pattern variable is a fresh name: a Go local named v is a mutable
	// variable of Lean, which a pattern inside (← ...) cannot shadow (#775).
	v := f.tmp("asv")
	some := v
	if p.wrap {
		some = "(some " + v + ")"
	}
	return fmt.Sprintf("(← match %s with | some %s => pure %s | none => throw (.panic \"interface conversion\"))", p.s, v, some)
}

// assertOk translates `v, ok := x.(T)` on an any or an error: the value (the
// zero value of T if the dynamic type is not T) and the Bool.
func (f *funcCtx) assertOk(e *ast.TypeAssertExpr, blankValue bool) (string, bool) {
	t := f.t
	subject := t.info.Types[e.X].Type
	target := t.info.Types[e.Type].Type
	noError, known := f.holdsNoError(e.X)
	p := f.probeOf(e, atom(f.value(e.X)), subject, target, noError, known)
	if !p.ok {
		return "", false
	}
	if p.opaque {
		if !blankValue {
			t.opaqueUse(e, target)
			return "", false
		}
		// The value is not used: the model keeps x.
		return fmt.Sprintf("match %s with | some v => (v, true) | none => (GoAny.nil, false)", p.s), true
	}
	some := "v"
	if p.wrap {
		some = "(some v)"
	}
	return fmt.Sprintf("match %s with | some v => (%s, true) | none => (%s, false)", p.s, some, t.zero(target, e)), true
}

// dynTypeSwitch translates a type switch on an any or an error: an if-let
// chain, because a case can be a type that GoAny has no case for.
func (f *funcCtx) dynTypeSwitch(s *ast.TypeSwitchStmt, x ast.Expr, subject types.Type, ind int) {
	t := f.t
	xs := f.tmp("x")
	f.line(ind, fmt.Sprintf("let %s := %s", xs, f.value(x)))
	isNilTest := xs + ".isNil"
	if isError(subject) {
		isNilTest = xs + ".isNone"
	}
	var def *ast.CaseClause
	first := true
	noError, known := f.holdsNoError(x)
	f.switches++
	for _, c := range s.Body.List {
		cc := c.(*ast.CaseClause)
		if cc.List == nil {
			def = cc
			continue
		}
		obj := t.info.Implicits[cc]
		bind := func(valueLine string) {
			if obj != nil {
				f.line(ind+1, fmt.Sprintf("let %s := %s", f.declare(obj, obj.Name(), 0), valueLine))
			}
		}
		head := "if "
		if !first {
			head = "else if "
		}
		first = false
		// The cases after a case error do not see an error.
		for _, ce := range cc.List {
			noError = noError || isError(t.info.Types[ce].Type)
		}
		if len(cc.List) == 1 {
			switch {
			case isNil(t.info, cc.List[0]):
				f.line(ind, head+isNilTest+" then")
				bind(xs)
			default:
				p := f.probeOf(cc, xs, subject, t.info.Types[cc.List[0]].Type, noError, known)
				if !p.ok {
					continue
				}
				if p.opaque {
					if obj != nil && t.usesObj(cc, obj) {
						t.opaqueUse(cc, t.info.Types[cc.List[0]].Type)
						continue
					}
					f.line(ind, fmt.Sprintf("%s%s.isSome then", head, p.s))
					f.block(cc.Body, ind+1)
					continue
				}
				tmp := f.tmp("v")
				f.line(ind, fmt.Sprintf("%slet some %s := %s then", head, tmp, p.s))
				if p.wrap {
					bind("some " + tmp)
				} else {
					bind(tmp)
				}
			}
		} else {
			// More than one type: the value keeps the type of the switch.
			var tests []string
			for _, ce := range cc.List {
				if isNil(t.info, ce) {
					tests = append(tests, isNilTest)
					continue
				}
				p := f.probeOf(cc, xs, subject, t.info.Types[ce].Type, noError, known)
				if !p.ok {
					continue
				}
				tests = append(tests, p.s+".isSome")
			}
			if len(tests) == 0 {
				continue
			}
			f.line(ind, head+strings.Join(tests, " || ")+" then")
			bind(xs)
		}
		f.block(cc.Body, ind+1)
	}
	if def != nil {
		if first {
			f.line(ind, "do")
			f.block(def.Body, ind+1)
		} else {
			f.line(ind, "else")
			f.block(def.Body, ind+1)
		}
	} else if !first {
		f.line(ind, "else")
		f.line(ind+1, "pure ()")
	}
	f.switches--
}
