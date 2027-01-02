// Package quiet gives a value to functions that call only the methods that the library calls
// when it reads a value. Foo is not one, so no function here has the state.
package quiet

import "example.com/depiface/runs"

var N int

type J struct{ X int }

func (J) Foo() { N++ }

func (J) Error() string { return "j" }

//lean:trusted
//lean:ensures true
func Text() { _ = runs.Text(J{1}) }

//lean:trusted
//lean:ensures true
func JSON() { _ = runs.JSON(J{1}) }
