// Package deferrecvreject defers a method of an interface of the standard library, which the
// model would look for when the call runs (issue #1840).
package deferrecvreject

import (
	"os"
	"reflect"
)

//lean:ensures true
func Type() {
	var t reflect.Type
	defer t.Kind()
}

//lean:ensures true
func Info(name string) {
	info, _ := os.Stat(name)
	defer info.Name()
}
