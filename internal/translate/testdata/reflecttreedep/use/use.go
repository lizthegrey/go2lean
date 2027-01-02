// Package use gives a pointer to its own string.
package use

import "example.com/reflecttreedep/fill"

//lean:may_panic
//lean:ensures result == "a"
func Use() string {
	s := "a"
	fill.Set(&s)
	return s
}
