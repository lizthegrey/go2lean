// Package reflecttreereject has what the model of a reflect.Value that can write does not have.
package reflecttreereject

import (
	"fmt"
	"reflect"
)

// The caller can give a pointer to the memory of p in spec.
func Param(spec any, p *string) string {
	reflect.ValueOf(spec).Elem().SetString("x")
	return *p
}

func Slice(spec any, b []byte) { reflect.ValueOf(spec).Elem().SetString(string(b)) }

func Error(spec any, err error) string {
	reflect.ValueOf(spec).Elem().SetString("x")
	return err.Error()
}

// a and b can have the same memory.
func Two(a, b any) {
	reflect.ValueOf(a).Elem().SetString("x")
	reflect.ValueOf(b).Elem().SetString("y")
}

func Assert(spec any) string {
	reflect.ValueOf(spec).Elem().SetString("x")
	return *spec.(*string)
}

func Print(spec any) string { return fmt.Sprint(spec) }

func Out(spec any) any { return reflect.ValueOf(spec).Elem().Interface() }

func Other(s *string) { reflect.ValueOf(s).Elem().SetString("x") }

func Number() { Kind(3) }

func Kind(spec any) reflect.Kind { return reflect.ValueOf(spec).Kind() }

type holder struct{ v reflect.Value }

func Hold(spec any) {
	h := holder{reflect.ValueOf(spec).Elem()}
	h.v.SetString("x")
}

func Values(spec any) {
	vs := []reflect.Value{reflect.ValueOf(spec).Elem()}
	vs[0].SetString("x")
}

func Equal(spec any) bool { return reflect.ValueOf(spec) == reflect.ValueOf(spec) }

func Zero() {
	var v reflect.Value
	v.SetString("x")
}

func Literal(spec any) {
	f := func() { reflect.ValueOf(spec).Elem().SetString("x") }
	f()
}

func Defer(spec any) { defer reflect.ValueOf(spec).Elem().SetString("x") }

func Go(spec any) { go reflect.ValueOf(spec).Elem().SetString("x") }

// These methods are not in the list.
func Methods(spec any) {
	v := reflect.ValueOf(spec).Elem()
	v.SetInt(3)
	v.Set(reflect.ValueOf(spec))
	_ = v.Len()
	_ = v.Type().Name()
	_ = v.Kind().String()
}
