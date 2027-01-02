// Package own has a variable that changes, and calls a package with one that no model has.
package own

import "example.com/hidden/only"

var n int

func Inc() { n++ }

//lean:trusted
//lean:ensures true
func Failed() bool { return only.Failed() }
