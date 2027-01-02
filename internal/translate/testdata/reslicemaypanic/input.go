package reslicemaypanic

// Issue #400: Go allows s[:n] up to cap(s), and the model has no capacity. The
// contract of Reslice is false (it returns 3 in Go), and has no proof: the
// error postcondition excludes a slice past its length.

//lean:may_panic
//lean:ensures result == 99
func Reslice() int {
	s := make([]int, 1, 4)
	t := s[:3]
	return len(t)
}

// Three indexes: the bound is max.
//
//lean:may_panic
func Reslice3(s []int, n int) int {
	t := s[0:0:n]
	return len(t)
}

// The bound is len(s), a constant 0, absent, a string or an array:
// the error postcondition permits each error.

//lean:may_panic
func Fine(s []int, str string, a [4]int) int {
	t := s[1:len(s)]
	u := s[:0]
	v := s[1:]
	w := str[:2]
	x := a[:3]
	y := s[0:len(s):len(s)]
	return len(t) + len(u) + len(v) + len(w) + len(x) + len(y)
}

// No //lean:may_panic, so the proof shows that the model does
// not panic, and then Go does not.
//
//lean:requires n <= len(s)
//lean:ensures result == n
func NoPanic(s []int, n int) int {
	t := s[:n]
	return len(t)
}

// Bounded has a proof: its precondition bounds n.
//
//lean:may_panic
//lean:requires n <= len(s)
//lean:ensures result == n
func Bounded(s []int, n int) int { return len(s[:n]) }

// Calls uses the contract of Bounded.
//
//lean:may_panic
//lean:ensures result == 2
func Calls(s []int) int {
	if len(s) < 2 {
		panic("short")
	}
	return Bounded(s, 2)
}

func caught() { recover() }

// Cap is false, as Reslice is: nothing recovers a slice past its length.
//
//lean:ensures result == 0
func Cap(s []int, n int) int {
	defer caught()
	return len(s[:n]) - len(s[:n]) + 1
}

// CapBounded recovers the panic of a negative n.
//
//lean:requires n <= len(s)
//lean:ensures n < 0 || result == n
//lean:ensures n >= 0 || result == 0
func CapBounded(s []int, n int) int {
	defer caught()
	return len(s[:n])
}

func part(s []int, n int) int { return len(s[:n]) }

// CapCall is Cap with a call.
//
//lean:ensures result == 0
func CapCall(s []int, n int) int {
	defer caught()
	return part(s, n) - part(s, n) + 1
}

// OnPanic is false: Go returns 3 for a slice with more capacity.
//
//lean:on_panic n > len(s)
//lean:ensures result == 99
func OnPanic(s []int, n int) int { return len(s[:n]) }

// OnPanicBounded panics for a negative n only.
//
//lean:requires n <= len(s)
//lean:on_panic n < 0
//lean:ensures result == n
func OnPanicBounded(s []int, n int) int { return len(s[:n]) }

// CopyPart copies a part.
//
//lean:requires n <= len(src)
//lean:on_panic n < 0
//lean:ensures result <= n
func CopyPart(dst, src []byte, n int) int { return copy(dst, src[:n]) }
