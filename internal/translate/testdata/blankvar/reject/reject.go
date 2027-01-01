// Package reject has values that run code or can panic, and real uses of the interface.
package reject

import (
	"fmt"

	"example.com/blankvar/lib"
)

var N int

type T struct{ n int }

func (t *T) Add(n int) { t.n += n }

func (t *T) Len() int { return t.n }

type V struct{ X int }

func (v V) String() string { return "v" }

func f() lib.Q { N++; return nil }

var s []int

func G() int { return 1 }

var _ lib.Q = f()

var _ = [1]int(s)

var _ = map[any]int{1: 1, any(2): 2}

var _ = V{X: s[0]}

var _ = func() int { N++; return 1 }()

var _ fmt.Stringer = V{X: G()}

var _ lib.Q = (*T)(nil)

// The declaration above does not make these uses right.
var Named lib.Q = (*T)(nil)

func Param(q lib.Q) int { return q.Len() }

func Local(t *T) {
	var _ lib.Q = t
	var q lib.Q = t
	q.Add(1)
}

// One of the names is a variable.
var Limit, _ = 5, lib.Q(nil)

func Add(n int) int { N += n; return N }

var _ = Add(1)

// It panics in Go.
var _ = [1]int([]int(nil))
