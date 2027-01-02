// Package condcallsheap has the functions of condcalls, with an iterator that holds and writes
// //lean:heap nodes.
package condcallsheap

//lean:heap
type Node struct {
	next *Node
	v    int
}

// It walks over a ring, and counts in each node.
type It struct {
	n    *Node
	N, I int
}

//lean:may_panic
func (t *It) Next() bool {
	if t.I < t.N && t.I < 20 && t.I > -5 {
		t.I++
		t.n = t.n.next
		t.n.v++
		return true
	}
	return false
}

//lean:may_panic
func (t *It) Pop() int {
	if t.I > 50 || t.I < -5 {
		return 1 << 40
	}
	t.I++
	t.n.v += 10
	return t.I
}

//lean:may_panic
func take(xs []int, n int) bool {
	if n < len(xs) && xs[n] > 0 {
		xs[n] = 0
		return true
	}
	return false
}

func sum(xs []int) int {
	s := 0
	for _, x := range xs {
		s = s*3 + x
	}
	return s
}

//lean:may_panic
func Loop(t *It) int {
	s := 0
	//lean:decreases 100 - t.I
	for t.Next() {
		s += t.I
	}
	return s
}

//lean:may_panic
func LoopAnd(t *It, k int) (int, int) {
	n := 0
	//lean:decreases 100 - t.I
	for n < k && t.Next() {
		n += 2
	}
	return n, t.I
}

//lean:may_panic
func LoopOr(t *It, k int) (int, int) {
	n := 0
	//lean:decreases 100 - t.I
	for n < k%5 || t.Next() {
		n++
	}
	return n, t.I
}

//lean:may_panic
func LoopNot(t *It, k int) (int, int) {
	n := 0
	//lean:decreases 100 - t.I
	for !(n >= k || !t.Next()) {
		n++
	}
	return n, t.I
}

//lean:may_panic
func LoopMix(t *It, k int) (int, int) {
	n := 0
	//lean:decreases 100 - t.I
	for (n < 2 || t.Next()) && (k > 3 || !t.Next() || t.Next()) {
		n++
	}
	return n, t.I
}

//lean:may_panic
func LoopAfter(t *It, k int) (int, int) {
	n := 0
	//lean:decreases 100 - t.I
	for t.Next() && n < k {
		n++
	}
	return n, t.I
}

//lean:may_panic
func Post(t *It, k int) (int, int) {
	s := 0
	//lean:decreases 100 - t.I
	for i := 0; t.Next(); i++ {
		if i == k%4 {
			continue
		}
		if i > 6 {
			break
		}
		s += i
	}
	return s, t.I
}

//lean:may_panic
func Ret(t *It, k int) int {
	//lean:decreases 100 - t.I
	for t.Next() {
		if t.I > k {
			return t.Pop()
		}
	}
	return -t.I
}

//lean:may_panic
func Nested(t, u *It) (int, int, int) {
	s := 0
	//lean:decreases 100 - t.I
	for t.Next() {
		//lean:decreases 100 - u.I
		for u.Next() {
			s++
			if s%3 == 0 {
				break
			}
		}
		s += 10
	}
	return s, t.I, u.I
}

//lean:may_panic
func Label(t, u *It) (int, int, int) {
	s := 0
	//lean:decreases 100 - t.I
outer:
	for t.Next() {
		//lean:decreases 100 - u.I
		for u.Next() {
			s++
			if s%3 == 0 {
				continue outer
			}
			if s > 7 {
				break outer
			}
		}
		s += 10
	}
	return s, t.I, u.I
}

//lean:may_panic
func IfAnd(t *It, b bool) int {
	if b && t.Next() {
		return 100 + t.I
	}
	return t.I
}

//lean:may_panic
func IfInit(t *It, k int) int {
	if z := k % 7; z > 2 && t.Next() {
		return z + t.I
	}
	return t.I
}

//lean:may_panic
func IfElse(t *It, k int) int {
	x := 0
	if k%3 == 0 && t.Next() {
		x = 1
	} else if k%3 == 1 || !t.Next() {
		x = 2
	} else {
		x = 3
	}
	return 10*t.I + x
}

//lean:may_panic
func IfDeep(t *It, a, b bool) int {
	x := 0
	if a && (b || t.Next()) && (t.Next() || b) {
		x = 1
	}
	return 10*t.I + x
}

//lean:may_panic
func RetOr(t *It, b bool) bool { return b || t.Next() }

//lean:may_panic
func RetNot(t *It, b bool) bool { return !(b && !t.Next()) }

//lean:may_panic
func Named(t *It, b bool) (ok bool) { ok = b && t.Next(); return }

//lean:may_panic
func Define(t *It, b bool) int {
	ok := b || t.Next() && t.Next()
	if ok {
		return t.I
	}
	return -t.I
}

//lean:may_panic
func Panics(t *It, xs []int, k int) int {
	if k >= 0 && xs[k] > 2 && t.Next() {
		return t.I
	}
	return 0
}

//lean:may_panic
func PanicLoop(t *It, xs []int) int {
	n := 0
	//lean:decreases 100 - t.I
	for xs[n] != 0 && t.Next() {
		n++
	}
	return n
}

//lean:may_panic
func Num(t *It, k int) int {
	n := 0
	//lean:decreases 100 - t.I
	for t.Pop() < k {
		n++
	}
	return n*100 + t.I
}

//lean:may_panic
func Switch(t *It, k int) int {
	switch {
	case k > 3:
		if k > 5 || t.Next() {
			return 1
		}
	case k < 0:
		return t.Pop()
	}
	return 100 + t.I
}

//lean:may_panic
func Slice(xs []int, k int) (int, int) {
	n := 0
	//lean:decreases 100 - n
	for n < k && take(xs, n) {
		n++
	}
	return n, sum(xs)
}
