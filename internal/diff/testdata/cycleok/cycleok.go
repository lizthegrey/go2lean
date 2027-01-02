// Package cycleok has stores of a node beside another name of it, which make no cycle (issue
// #1877). See cyclereject.
package cycleok

type T struct {
	next *T
	l, r *T
	k    int
}

func Push(x int) bool {
	a := &T{k: 1}
	b := &T{next: a}
	c := &T{next: b}
	return c.next.next.next == nil
}

func Link(x int) bool {
	a := &T{k: 1}
	b := &T{k: 2}
	a.next = b
	return a.next.next == nil
}

func Unlink(x int) bool {
	a := &T{k: 1, next: &T{next: &T{k: 4}}}
	a.next = a.next.next
	return a.next.k == 4
}

func Two(x int) bool {
	a := &T{k: 1}
	b := &T{next: &T{k: 3}}
	a.next = b
	a.l = &T{k: x}
	return a.next.next.next == nil
}

func Ins(x int) bool {
	a := &T{k: 1, next: &T{k: 2}}
	b := &T{next: a.next}
	a.next = b
	return a.next.next.k == 2
}

func Below(x int) bool {
	a := &T{k: 1, next: &T{next: &T{k: 7}}}
	b := &T{next: a}
	a.next = b.next.next.next
	return a.next.k == 7
}

func Side(x int) bool {
	a := &T{k: 1}
	b := &T{next: a, l: &T{k: 5}}
	a.next = b.l
	return a.next.k == 5
}

func K(x int) bool {
	a := &T{k: 1}
	b := &T{next: a, k: 9}
	a.k = b.k
	return a.k == 9
}

func Append(x int) bool {
	a := &T{k: 1}
	h := &T{next: a}
	h = &T{next: h, l: &T{k: 3}}
	return h.next.next.k == 1
}

func Swap(x int) bool {
	a, b := &T{next: &T{k: 1}}, &T{next: &T{k: 2}}
	a.next, b.next = b.next, a.next
	return a.next.k == 2 && b.next.k == 1
}

func SwapElements(x int) bool {
	xs := []*T{&T{k: 1}, &T{k: 2}}
	xs[0], xs[1] = xs[1], xs[0]
	return xs[0].k == 2
}

func SwapSlices(x int) bool {
	s := [][]int{{1}, {2}}
	s[0], s[1] = s[1], s[0]
	return s[0][0] == 2
}

func Both(x int) bool {
	a := &T{}
	a.next, a.k = &T{k: 2}, 5
	return a.next.k == 2 && a.k == 5
}

func TwoTargets(x int) bool {
	a, b, c := &T{}, &T{}, &T{k: 3}
	a.next, b.k = c, 9
	return a.next.k == 3 && b.k == 9
}

func Pop(x int) bool {
	s := []*T{&T{k: 1}, &T{k: 2}}
	var y *T
	y, s = s[1], s[:1]
	return y.k == 2 && len(s) == 1
}

func SetNil(x int) bool {
	a := &T{next: &T{k: 4}}
	var y *T
	y, a.next = a.next, nil
	return y.k == 4 && a.next == nil
}

func Prepend(x int) bool {
	a := &T{next: &T{k: 4}}
	a.next, a.k = &T{next: a.next}, 2
	return a.next.next.k == 4
}

func Move(x int) bool {
	a, b := &T{next: &T{k: 4}}, &T{}
	b.next, a.next = a.next, nil
	return b.next.k == 4
}

func OtherElement(x int) bool {
	s := [][]int{{1}, {2}}
	var r []int
	r, s[1][0] = s[0], 7
	return r[0] == 1
}

func CopyOfStruct(x int) bool {
	c := &T{k: 3}
	y := T{}
	y, c.k = *c, 9
	return y.k == 3
}

func fresh(k int) (*T, int) { return &T{k: k}, k + 1 }

func insert(t *T, k int) (*T, bool) { return &T{k: k, next: t}, true }

// CallFresh has a call that gives new memory for one target, and a value for another.
func CallFresh(x int) bool {
	a, c := &T{}, &T{k: 3}
	a.next, c.k = fresh(x)
	return a.next.k == x && c.k == x+1
}

// CallInsert writes the field that the call reads.
func CallInsert(x int) bool {
	a := &T{next: &T{k: 1}}
	var ok bool
	a.next, ok = insert(a.next, x)
	return ok && a.next.k == x && a.next.next.k == 1
}
