// Package targetorderreject has an index in a target that reads what the call on the
// right side writes, in a form that the Go compiler can evaluate before the call or
// after it (issue #1204).
package targetorderreject

type pt struct{ a, b int }

type S struct {
	s string
	w []int
}

//lean:ensures true
func set(w []int) int {
	if len(w) > 0 {
		w[0] = 2
	}
	return 5
}

//lean:ensures true
func (s *S) next() int {
	s.s = "bb"
	return 5
}

//lean:requires 0 < len(w) && m != nil
//lean:ensures true
func Struct(m map[pt]int, w []int) { m[pt{w[0], 0}] = set(w) }

//lean:requires 0 < len(w) && m != nil
//lean:ensures true
func Bool(m map[bool]int, w []int) { m[w[0] < 2] = set(w) }

//lean:requires 0 < len(w) && m != nil
//lean:ensures true
func Small(m map[uint8]int, w []int) { m[uint8(w[0])] = set(w) }

//lean:requires s != nil && 0 < len(s.s) && m != nil
//lean:ensures true
func (s *S) Part(m map[string]int) { m[s.s[:1]] = s.next() }

//lean:requires s != nil && 0 < len(s.s) && m != nil
//lean:ensures true
func (s *S) Convert(m map[int]int) { m[int([]byte(s.s)[0])] = s.next() }

//lean:requires s != nil && m != nil
//lean:ensures true
func (s *S) Join(m map[string]int) { m[s.s+"x"] = s.next() }

//lean:ensures true
func set2(w []int) (n int, ok bool) {
	if len(w) > 0 {
		w[0] = 2
	}
	return 5, true
}

// Inner reads a map in the index: the key of that map counts too.
//
//lean:requires 0 < len(w) && 0 < len(z) && m != nil
//lean:may_panic
//lean:ensures true
func Inner(m map[uint8]int, z, w []int) (ok bool) {
	z[m[uint8(w[0])]], ok = set2(w)
	return ok
}

//lean:requires 0 < len(w) && 0 < len(z) && m != nil
//lean:may_panic
//lean:ensures true
func InnerOne(m map[uint8]int, z, w []int) { z[m[uint8(w[0])]] = set(w) }

type A struct{ b [1]int }

func (a *A) next() (n int, ok bool) {
	a.b[0] = 2
	return 5, true
}

// Array has a key that is a place, which Go copies before the call.
//
//lean:requires m != nil
//lean:ensures true
func Array(m map[[1]int]int) (ok bool) {
	a := A{b: [1]int{1}}
	m[a.b], ok = a.next()
	return ok
}

// Closure has a key that a function literal writes.
//
//lean:requires m != nil
//lean:ensures true
func Closure(m map[uint8]int) {
	k := uint8(1)
	f := func() int { k = 2; return 5 }
	m[k] = f()
}

// Generic has elements of a size that is not known.
//
//lean:requires 0 < len(w) && m != nil
//lean:ensures true
func Generic[T any](m map[int]T, w []int, x T) { m[w[0]] = give(w, x) }

//lean:ensures true
func give[T any](w []int, x T) T {
	if len(w) > 0 {
		w[0] = 2
	}
	return x
}
