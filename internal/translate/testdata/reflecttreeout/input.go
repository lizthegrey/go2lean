// Package reflecttreeout has functions that write through a reflect.Value and have no contract. They
// are not in the model, and the other functions have the model that they have without them.
package reflecttreeout

import "reflect"

func Fill(spec any, text string) {
	v := reflect.ValueOf(spec).Elem()
	for i := 0; i < v.NumField(); i++ {
		v.Field(i).SetString(text)
	}
}

// Other uses a method that the model of Fill does not have either.
func Other(spec any) {
	v := reflect.ValueOf(spec).Elem()
	v.SetString("a")
	v.Set(reflect.Zero(v.Type()))
}

var n int

//lean:requires n < 100
//lean:ensures result == old(n) + 1
func Next() int {
	n++
	return n
}

//lean:ensures result == int(x) + 1
func Literal(x int8) int {
	f := func(y int) int { return y + 1 }
	return f(int(x))
}

//lean:trusted
//lean:ensures result >= 0
func clock() int { return 3 }

//lean:ensures result >= 0
func Now() int { return clock() }

//lean:ensures result == (a == nil)
func IsNil(a any) bool { return a == nil }

//lean:ensures result
func SameType(a int) bool { return reflect.TypeOf(a) == reflect.TypeOf(1) }
