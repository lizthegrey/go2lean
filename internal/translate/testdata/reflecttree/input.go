// Package reflecttree writes the value of its caller through a reflect.Value.
package reflecttree

import (
	"errors"
	"reflect"
)

// ErrKind is an exported variable, but nothing can write the error behind it.
var ErrKind = errors.New("kind")

var word = "w"

// Kind reads the kind, and writes nothing.
//
//lean:requires spec != nil
func Kind(spec any) reflect.Kind { return reflect.ValueOf(spec).Kind() }

// Set writes the string that spec points to.
//
//lean:may_panic
func Set(spec any, text string) {
	v := reflect.ValueOf(spec).Elem()
	v.SetString(text)
}

// Twice gives its argument to another function.
//
//lean:may_panic
func Twice(spec any) {
	Set(spec, "a")
	Set(spec, "b")
}

// has reads a field of v.
func has(v reflect.Value, i int) bool {
	return v.IsValid() && v.Kind() == reflect.Struct && 0 <= i && i < v.NumField() && v.Field(i).CanAddr()
}

func elem(v reflect.Value) reflect.Value { return v.Elem() }

// Swap has two names for one place.
//
//lean:may_panic
func Swap(spec any, n int) bool {
	v, w := reflect.ValueOf(spec), reflect.ValueOf(spec)
	v, w = elem(w), elem(v)
	if has(v, n) && w.CanSet() {
		f := v.Field(n)
		f.SetString("x")
		return true
	}
	return false
}

// Word gives an error for a value that is not a pointer to a string.
func Word(spec any) error {
	v := reflect.ValueOf(spec)
	if v.Kind() != reflect.Ptr || v.Elem().Kind() != reflect.String {
		return ErrKind
	}
	v.Elem().SetString(word)
	return nil
}
