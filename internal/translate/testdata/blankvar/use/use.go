// Package use asks the compiler if its types implement interfaces: the declarations have
// no part in the model.
package use

import (
	"fmt"

	"example.com/blankvar/lib"
)

type T struct{ n int }

func (t *T) Add(n int) { t.n += n }

func (t *T) Len() int { return t.n }

type V struct{ X int }

func (v V) String() string { return "v" }

var (
	_    lib.Q        = (*T)(nil)
	_    lib.Q        = &T{}
	_    fmt.Stringer = V{X: 1}
	_                 = fmt.Stringer(V{})
	_    lib.Q        = new(T)
	_    lib.Q
	_, _ lib.Q = (*T)(nil), &T{n: 2}
)

func G() int { return 1 }

var _ interface{ Len() int } = (*T)(nil)

// Other declarations of the group stay.
var (
	Limit       = 5
	_     lib.Q = (*T)(nil)
	Name        = "x"
)

//lean:ensures result == 5
func Max() int { return Limit }

//lean:ensures len(result) == 1
func Text() string { return Name }
