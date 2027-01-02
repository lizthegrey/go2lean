// Package fill writes the value of its caller.
package fill

import "reflect"

//lean:may_panic
func Set(spec any) { reflect.ValueOf(spec).Elem().SetString("x") }
