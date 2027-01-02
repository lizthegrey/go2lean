package diff

import (
	"fmt"
	"go/types"

	"github.com/kitproj/go2lean/internal/translate"
)

// goPlainHelper prints a value as fmt.Sprint does, but it does not call the
// String methods of the types of the package under test: the model prints the
// fields and the elements, and does not run String. fmt calls the method of
// an element of a slice, and of an exported field, too. A value of a type of
// another package, a pointer, a map and an interface are left to fmt, as is a
// type with an Error method, which the model runs. An any, and what has one in it,
// is not (go2leanAny).
const goPlainHelper = `type go2leanHere struct{}

var go2leanErrType = reflect.TypeOf((*error)(nil)).Elem()

func go2leanHasAny(t reflect.Type, seen map[reflect.Type]bool) bool {
	if seen[t] || t.Implements(go2leanErrType) {
		return false
	}
	seen[t] = true
	switch t.Kind() {
	case reflect.Interface:
		return t.NumMethod() == 0
	case reflect.Slice, reflect.Array:
		return go2leanHasAny(t.Elem(), seen)
	case reflect.Map:
		return go2leanHasAny(t.Key(), seen) || go2leanHasAny(t.Elem(), seen)
	case reflect.Struct:
		for i := 0; i < t.NumField(); i++ {
			if go2leanHasAny(t.Field(i).Type, seen) {
				return true
			}
		}
	}
	return false
}

// go2leanAny prints a value in an any as the Lean side does (leanShowAny): each
// type in it with its name, and each named type with its import path.
func go2leanAny(v reflect.Value) string {
	if !v.IsValid() {
		return "<nil>"
	}
	// A copy that has an address, to read the fields that are not exported.
	if !v.CanAddr() {
		c := reflect.New(v.Type()).Elem()
		c.Set(v)
		v = c
	}
	t := v.Type()
	if t.Kind() == reflect.Interface && v.IsNil() {
		return "<nil>"
	}
	if t.Implements(go2leanErrType) {
		return go2leanShow(v.Interface())
	}
	if t.Kind() == reflect.Interface {
		return go2leanAny(v.Elem())
	}
	open, end := "", ""
	if t.Name() != "" && t.PkgPath() != "" {
		path := t.PkgPath()
		if path == reflect.TypeOf(go2leanHere{}).PkgPath() {
			path = go2leanPath
		}
		open, end = path+"."+t.Name()+"{", "}"
	}
	var parts []string
	switch v.Kind() {
	case reflect.Struct:
		for i := 0; i < v.NumField(); i++ {
			f := v.Field(i)
			parts = append(parts, go2leanAny(reflect.NewAt(f.Type(), f.Addr().UnsafePointer()).Elem()))
		}
		return open + strings.Join(parts, " ") + end
	case reflect.Slice, reflect.Array:
		for i := 0; i < v.Len(); i++ {
			parts = append(parts, go2leanAny(v.Index(i)))
		}
		return open + "[" + strings.Join(parts, " ") + "]" + end
	case reflect.Ptr:
		if v.IsNil() {
			return open + "<nil>" + end
		}
		return open + "&" + go2leanAny(v.Elem()) + end
	case reflect.Float64:
		return open + "float64(" + go2leanF64(v.Float()) + ")" + end
	case reflect.Float32:
		return open + "float32(" + go2leanF32(float32(v.Float())) + ")" + end
	}
	return open + v.Kind().String() + "(" + go2leanBasic(v) + ")" + end
}

func go2leanBasic(v reflect.Value) string {
	switch v.Kind() {
	case reflect.Bool:
		return fmt.Sprint(v.Bool())
	case reflect.String:
		return v.String()
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		return fmt.Sprint(v.Int())
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr:
		return fmt.Sprint(v.Uint())
	}
	return fmt.Sprint(v)
}

func go2leanLess(a, b reflect.Value) bool {
	switch a.Kind() {
	case reflect.String:
		return a.String() < b.String()
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		return a.Int() < b.Int()
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr:
		return a.Uint() < b.Uint()
	case reflect.Bool:
		return !a.Bool() && b.Bool()
	}
	return go2leanPlain(a) < go2leanPlain(b)
}

func go2leanPlain(v reflect.Value) string {
	here := reflect.TypeOf(go2leanHere{}).PkgPath()
	t := v.Type()
	hasAny := go2leanHasAny(t, map[reflect.Type]bool{})
	if hasAny && v.Kind() == reflect.Interface {
		return go2leanAny(v.Elem())
	}
	if !hasAny && t.Name() != "" && t.PkgPath() != "" && t.PkgPath() != here || t.Implements(go2leanErrType) {
		if v.CanInterface() {
			return go2leanShow(v.Interface())
		}
		return fmt.Sprint(v)
	}
	var parts []string
	switch v.Kind() {
	case reflect.Struct:
		if hasAny && !v.CanAddr() {
			c := reflect.New(t).Elem()
			c.Set(v)
			v = c
		}
		for i := 0; i < v.NumField(); i++ {
			f := v.Field(i)
			if hasAny {
				// Also a field that is not exported.
				f = reflect.NewAt(f.Type(), f.Addr().UnsafePointer()).Elem()
			}
			parts = append(parts, go2leanPlain(f))
		}
		return "{" + strings.Join(parts, " ") + "}"
	case reflect.Slice, reflect.Array:
		for i := 0; i < v.Len(); i++ {
			parts = append(parts, go2leanPlain(v.Index(i)))
		}
		return "[" + strings.Join(parts, " ") + "]"
	case reflect.Map:
		if !hasAny {
			return fmt.Sprint(v)
		}
		keys := v.MapKeys()
		for i := range keys {
			for j := i; j > 0 && go2leanLess(keys[j], keys[j-1]); j-- {
				keys[j], keys[j-1] = keys[j-1], keys[j]
			}
		}
		for _, k := range keys {
			parts = append(parts, go2leanPlain(k)+":"+go2leanPlain(v.MapIndex(k)))
		}
		return "map[" + strings.Join(parts, " ") + "]"
	}
	return go2leanBasic(v)
}

`

// hidesString tells if fmt.Sprint of a value of type t calls a String method
// of a type of pkg, for t itself, an element or a field (goPlainHelper). A
// basic type at the top is not one: goCall converts it.
func hidesString(t types.Type, pkg *types.Package) bool {
	if _, ok := t.Underlying().(*types.Basic); ok {
		return false
	}
	return callsString(t, pkg, map[types.Type]bool{})
}

func callsString(t types.Type, pkg *types.Package, seen map[types.Type]bool) bool {
	t = types.Unalias(t)
	if seen[t] {
		return false
	}
	seen[t] = true
	if n, ok := t.(*types.Named); ok {
		if n.Obj().Pkg() != pkg {
			return false
		}
		// The method set of *T has the methods of T too. fmt does not find a
		// String method of *T in a value: go2leanPlain prints it the same.
		ms := types.NewMethodSet(types.NewPointer(t))
		str := false
		for i := 0; i < ms.Len(); i++ {
			switch ms.At(i).Obj().Name() {
			case "Error":
				return false
			case "String":
				str = true
			}
		}
		if str {
			return true
		}
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if callsString(u.Field(i).Type(), pkg, seen) {
				return true
			}
		}
	case *types.Slice:
		return callsString(u.Elem(), pkg, seen)
	case *types.Array:
		return callsString(u.Elem(), pkg, seen)
	}
	return false
}

// goPlain gives goPlainHelper and the path that it prints for the package under test.
func goPlain(res *translate.Result) string {
	return goPlainHelper + fmt.Sprintf("const go2leanPath = %q\n\n", ownAnyPath(res.Any))
}

// showsAny tells if a value of type t is an any, or has one in it that is printed.
func showsAny(t types.Type, seen map[types.Type]bool) bool {
	t = types.Unalias(t)
	if seen[t] || printsError(t) {
		return false
	}
	seen[t] = true
	switch u := t.Underlying().(type) {
	case *types.Interface:
		return u.Empty()
	case *types.Slice:
		return showsAny(u.Elem(), seen)
	case *types.Array:
		return showsAny(u.Elem(), seen)
	case *types.Map:
		return showsAny(u.Key(), seen) || showsAny(u.Elem(), seen)
	case *types.Struct:
		for i := range u.NumFields() {
			if showsAny(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}
