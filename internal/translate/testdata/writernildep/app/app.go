// Package app compares a struct of another package of the module, with a writer
// in it, in a contract: Go compares the writers.
package app

import "writernildep/lib"

//lean:requires len(a) == 1 && len(b) == 1
//lean:ensures a == b
func Same(a, b [1]lib.Out) {}
