// Package app reaches the operation of package dep in an init function.
package app

import "example.com/anymapinit/dep"

var N int

func init() { N = dep.Len(map[any]int{}) }
