// Package calls reads a variable of package conf after a write that can change it.
package calls

import (
	"reflect"

	"example.com/reflecttreedep/conf"
)

//lean:may_panic
//lean:ensures result == "a"
func Set(spec any) string {
	reflect.ValueOf(spec).Elem().SetString("x")
	return conf.Name()
}
