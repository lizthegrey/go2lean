// Package shiftreject has copies in a slice whose elements hold memory, where an element
// has two names after the next statement, or another name sees a write (#1566).
package shiftreject

type N struct{ k int }

type T struct {
	ps, qs []*N
	rs     [][]int
}

type I int

var global []*N

// Alone has two names for the last element.
func Alone(s []*N, i int) { copy(s[i:], s[i+1:]) }

// The write is not over one of the two.
func DelFirst(s []*N, i int) {
	copy(s[i:], s[i+1:])
	s[i] = nil
}

func PutNext(s []*N, i int) {
	copy(s[i+1:], s[i:])
	s[i+1] = nil
}

func PutLast(s []*N, i int) {
	copy(s[i+1:], s[i:])
	s[len(s)-1] = nil
}

func LastButOne(s []*N, i int) {
	copy(s[i:], s[i+1:])
	s[len(s)-2] = nil
}

func LenOfOther(s, q []*N, i int) {
	copy(s[i:], s[i+1:])
	s[len(q)-1] = nil
}

func Add(s []*N, i int) {
	copy(s[i:], s[i+1:])
	s[len(s)+1] = nil
}

func OtherSlice(t *T, i int) {
	copy(t.ps[i:], t.ps[i+1:])
	t.qs[len(t.ps)-1] = nil
}

func OtherTarget(t *T, i int) {
	copy(t.ps[i:], t.qs[i+1:])
	t.ps[len(t.ps)-1] = nil
}

// The elements move by another number.
func ByTwo(s []*N, i int) {
	copy(s[i:], s[i+2:])
	s[len(s)-1] = nil
}

func PutTwo(s []*N, i int) {
	copy(s[i+2:], s[i:])
	s[i] = nil
}

func TwoIndexes(s []*N, i, j int) {
	copy(s[i:], s[j+1:])
	s[len(s)-1] = nil
}

func High(s []*N, i, n int) {
	copy(s[i:], s[i+1:n])
	s[len(s)-1] = nil
}

func Small(s []*N, i uint8) {
	copy(s[i+1:], s[i:])
	s[i] = nil
}

// Something is between the two, or in the value.
func Between(s []*N, i int) int {
	copy(s[i:], s[i+1:])
	n := s[len(s)-1].k
	s[len(s)-1] = nil
	return n
}

func BetweenVar(s []*N, i int) int {
	copy(s[i:], s[i+1:])
	var n = s[len(s)-1].k
	s[len(s)-1] = nil
	return n
}

func DelIf(s []*N, i int) {
	if i > 0 {
		copy(s[i:], s[i+1:])
	}
	s[len(s)-1] = nil
}

func PutElse(s []*N, i int) {
	if i > 0 {
		copy(s[i+1:], s[i:])
	} else {
		s[0] = nil
	}
	s[i] = nil
}

func Panics(s []*N, i int, x []int) {
	copy(s[i:], s[i+1:])
	s[len(s)-1] = &N{k: x[i]}
}

func Self(s []*N, i int) {
	copy(s[i:], s[i+1:])
	s[len(s)-1] = s[0]
}

func Itself(s [][]*N, i int) {
	copy(s[i+1:], s[i:])
	s[i] = s[i][1:]
}

func made(s []*N) *N { return &N{k: len(s)} }

func Call(s []*N, i int) {
	copy(s[i:], s[i+1:])
	s[len(s)-1] = made(s)
}

func Global(i int) {
	copy(global[i:], global[i+1:])
	global[len(global)-1] = nil
}

func Range(s [][]int, i int) (n int) {
	for k, x := range s {
		if k == i {
			copy(s[k:], s[k+1:])
			s[len(s)-1] = nil
		}
		n += len(x)
	}
	return n
}

// The element has another name, and its index changes.
func Held(s []*N, i int) int {
	x := s[1]
	copy(s[i:], s[i+1:])
	s[len(s)-1] = nil
	s[0].k = 7
	return x.k
}

func (t *T) del(i int) {
	copy(t.ps[i:], t.ps[i+1:])
	t.ps[len(t.ps)-1] = nil
}

func HeldCall(n int) int {
	t := &T{ps: []*N{&N{k: 1}, &N{k: 2}, &N{k: 3}}}
	x := t.ps[1]
	t.del(0)
	t.ps[0].k = n
	return x.k
}

// Twice has one element at two indexes before the delete.
func Twice(n int) int {
	x := &N{k: 1}
	s := []*N{&N{k: 0}, x, x, &N{k: 4}}
	copy(s[0:], s[1:])
	s[len(s)-1] = nil
	s[0].k = n
	return s[1].k
}

// Put gives the new element a second name.
func Put(s []*N, i, k int) int {
	x := &N{k: k}
	copy(s[i+1:], s[i:])
	s[i] = x
	s[i].k++
	return x.k
}

// Took writes the element that it gives back.
func Took(t *T, i int) *N {
	x := t.ps[i]
	copy(t.ps[i:], t.ps[i+1:])
	t.ps[len(t.ps)-1] = nil
	x.k = 3
	return x
}

// Rows writes a slice that another name has.
func Rows(t *T, i int) int {
	x := t.rs[2]
	copy(t.rs[i:], t.rs[i+1:])
	t.rs[len(t.rs)-1] = nil
	t.rs[1][0] = 3
	return x[0]
}
