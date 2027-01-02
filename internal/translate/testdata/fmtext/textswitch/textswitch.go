// Package textswitch: the text of the error comes from the switch of a pointer.
package textswitch

import (
	"fmt"

	x "example.org/x/textswitch"
)

//lean:trusted
func mk() error { return x.Get() }

//lean:trusted
func set() { x.Set() }

//lean:ensures result == true
func Run() bool {
	a := mk()
	s := fmt.Sprint(a)
	set()
	return s == fmt.Sprint(a)
}
