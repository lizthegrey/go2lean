// Package condcallsreject has calls that write an argument in conditions where the model has no
// statement for them, or where the rewrite does not help (issue #1566).
package condcallsreject

type Iter struct{ n, i int }

func (t *Iter) Next() bool {
	t.i++
	return t.i < t.n
}

type Holder struct{ ok bool }

// Case: Go makes the call only if no case before it is true.
func Case(t *Iter, b bool) int {
	switch {
	case b && t.Next():
		return 1
	}
	return 0
}

// Two: a return with two results.
func Two(t *Iter, b bool) (bool, int) { return b && t.Next(), 3 }

// Field: the target is no variable.
func Field(t *Iter, b bool, h *Holder) { h.ok = b && t.Next() }

// Arg: the condition is a part of an expression.
func Arg(t *Iter, b bool, k int) bool { return (b && t.Next()) == (k > 2) }

// Both: two calls in one comparison, in the condition of a loop.
func Both(t, u *Iter) int {
	n := 0
	//lean:decreases 10 - n
	for t.Next() == u.Next() {
		n++
	}
	return n
}

func take(xs []int, n int) bool {
	if n < len(xs) && xs[n] > 0 {
		xs[n] = 0
		return true
	}
	return false
}

// Shared: ys and xs are one memory.
func Shared(xs []int) int {
	ys := xs
	n := 0
	//lean:decreases 10 - n
	for n < 9 && take(xs, n) {
		n++
	}
	return ys[0] + n
}
