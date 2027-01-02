// Package callorderreject has two calls in one statement beside a read that Go can make before,
// between or after them (issue #1566).
package callorderreject

type Stack struct{ n int }

//lean:may_panic
func (s *Stack) Push() int {
	s.n++
	return s.n
}

func (s Stack) Len() int { return s.n }

type pusher interface{ Push() int }

func set(xs []int, i int) int {
	if 0 <= i && i < len(xs) {
		xs[i] = 0
		return 1
	}
	return 2
}

//lean:may_panic
func bump(p *int) int {
	*p++
	return *p
}

var total int

func add() int {
	total++
	return total
}

//lean:may_panic
func Field(s *Stack, xs []int) (int, int) {
	a, b := s.Push(), set(xs, s.n)
	return a, b
}

//lean:may_panic
func Beside(s *Stack) (int, int, int) { return s.Push(), s.n, s.Push() }

//lean:may_panic
func Value(s *Stack) (int, int) { return s.Push(), s.Len() }

//lean:may_panic
func Variable(k int, xs []int) (int, int) {
	x := k
	a, b := bump(&x), set(xs, x)
	return a, b
}

//lean:may_panic
func Global(s *Stack, xs []int) (int, int, int) { return s.Push(), add(), set(xs, total) }

//lean:may_panic
func Captured(s *Stack, xs []int) (int, int) {
	x := 0
	f := func() { x++ }
	f()
	return s.Push(), set(xs, x)
}

//lean:may_panic
func Divide(s *Stack, xs []int, k int) (int, int) { return s.Push(), set(xs, 10/k) }

//lean:may_panic
func Index(s *Stack, xs, ys []int) (int, int) { return s.Push(), set(xs, ys[0]) }

//lean:may_panic
func Map(m map[int]int, xs []int) (int, int) { return put(m), set(xs, len(m)) }

func put(m map[int]int) int {
	if m != nil {
		m[1] = 1
	}
	return 1
}

//lean:may_panic
func Interface(s *Stack, p pusher) (int, int) { return s.Push(), p.Push() }

//lean:may_panic
func FuncValue(s *Stack, f func() int) (int, int, int) { return s.Push(), f(), s.Push() }

//lean:may_panic
func Nested(s *Stack, xs []int) (int, int) { return s.Push(), set(xs, s.Push()) }

type holder struct{ s Stack }

//lean:may_panic
func Receiver(s *Stack, h *holder) (int, int) { return s.Push(), h.s.Push() }

func flag(b bool, xs []int) int {
	if b && len(xs) > 0 {
		xs[0] = 1
	}
	return 1
}

// Compare: == of two interface values can panic.
//
//lean:may_panic
func Compare(s *Stack, xs []int, v, w any) (int, int) { return s.Push(), flag(v == w, xs) }

type embeds struct{ *Stack }

//lean:may_panic
func Embedded(s *Stack, e embeds) (int, int) { return s.Push(), e.Push() }

//lean:heap
type node struct{ v int }

//lean:may_panic
func (n *node) Up() int {
	n.v++
	return n.v
}

//lean:may_panic
func renew(p **node) int {
	*p = &node{v: 50}
	return 1
}

// Pointer: renew changes n, and Go does not say when it reads n for the call of Up.
//
//lean:may_panic
func Pointer(k int) (int, int) {
	n := &node{v: k}
	a, b := renew(&n), n.Up()
	return a, b
}

//lean:may_panic
func PointerArgument(k int, xs []int) (int, int) {
	n := &node{v: k}
	a, b := renew(&n), up(n)
	return a, b
}

//lean:may_panic
func up(n *node) int { return n.Up() }
