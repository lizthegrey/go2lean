// Package reflecttreevar writes the value of its caller, and has a variable that changes.
package reflecttreevar

import "reflect"

var count int

func Set(spec any) { reflect.ValueOf(spec).Elem().SetString("x") }

func Next() int {
	count++
	return count
}
