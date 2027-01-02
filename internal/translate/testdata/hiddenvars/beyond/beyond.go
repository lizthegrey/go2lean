// Package beyond reads a variable in the state of store through step. The state of step is in the
// one of this package, and does not have that variable.
package beyond

import "example.com/hidden/step"

//lean:trusted
//lean:ensures true
func Count() int { return step.Step() + step.Count() }
