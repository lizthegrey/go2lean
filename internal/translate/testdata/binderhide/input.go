// Package binderhide has package variables with the names of binders that the
// model writes in a loop, which would hide them (issue #1202).
package binderhide

type S struct{ total int }

var old_h = S{total: 100}
var _h = S{total: 200}

var total int

// Loop reads old_h and _h in a loop whose invariant reads the state.
//
//lean:requires total == 7
//lean:ensures total == old(total)
func Loop() int {
	r := total
	//lean:invariant total == old(total)
	for range 1 {
		r = old_h.total + _h.total
	}
	return r
}

func Bump() { total++ }
