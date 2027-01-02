package closureiter

import "iter"

// Issue #1750: a range over an iterator of the program. The body of the loop is
// a function literal that the iterator gets.

type List struct{ xs []int }

// All gives the elements.
func (l *List) All() iter.Seq[int] {
	return func(yield func(int) bool) {
		for _, x := range l.xs {
			if !yield(x) {
				return
			}
		}
	}
}

// UpTo gives 0 to n-1.
func UpTo(n int) iter.Seq[int] {
	return func(yield func(int) bool) {
		//lean:invariant 0 <= i
		//lean:decreases n - i
		for i := 0; i < n; i++ {
			if !yield(i) {
				return
			}
		}
	}
}

// Walk is an iterator itself.
func (l *List) Walk(yield func(i, x int) bool) {
	for i, x := range l.xs {
		if !yield(i, x) {
			return
		}
	}
}

//lean:requires l != nil
func (l *List) Sum() int {
	n := 0
	//lean:callee requires l != nil
	for x := range l.All() {
		n += x
	}
	return n
}

// Find has a return in the loop, and continue and break.
//
//lean:requires l != nil
func (l *List) Find(y int) (int, bool) {
	skipped := 0
	//lean:callee requires l != nil
	for i, x := range l.Walk {
		if x < 0 {
			skipped++
			continue
		}
		if skipped > 3 {
			break
		}
		if x == y {
			return i, true
		}
	}
	return skipped, false
}

// Count has lines about the copy of the iterator and about the body.
//
//lean:requires 0 <= n && n <= 100
//lean:ensures result == n
func Count(n int) int {
	total := 0
	//lean:requires 0 <= total && total <= 1000
	//lean:callee requires total == 0 && 0 <= n && n <= 100
	//lean:callee ensures total == n
	//lean:ensures total == old(total) + 1 && result
	//lean:callee invariant total == i && i <= n
	for range UpTo(n) {
		total++
	}
	return total
}

// Pure changes no variable around the loop.
//
//lean:ensures result == n
func Pure(n int) int {
	for range UpTo(3) {
	}
	return n
}

// Nested has a return in a loop in a loop.
//
//lean:requires b <= 100
func Nested(a, b int) (int, int) {
	n := 0
	for x := range UpTo(a) {
		for y := range UpTo(b) {
			if x+y > 50 {
				return x, y
			}
			if y > x {
				break
			}
			n++
		}
	}
	return n, -1
}

// Each calls f for each element.
func (l *List) Each(f func(x int) bool) {
	for _, x := range l.xs {
		if !f(x) {
			return
		}
	}
}

// Two has a contract of a literal in a literal, after another call: the second
// pass has to know the lines that the first one moved.
//
//lean:requires l != nil
func (l *List) Two() (int, []int) {
	n := 0
	//lean:callee requires l != nil
	l.Each(func(x int) bool { n += x; return true })
	var all []int
	//lean:requires l != nil
	//lean:callee requires l != nil
	l.Each(func(x int) bool {
		i := 0
		//lean:requires 0 <= i && i <= len(all) && len(all) <= 1<<60
		//lean:callee requires l != nil && i == 0
		l.Each(func(y int) bool {
			if i == len(all) {
				all = append(all, 0)
			}
			all[i] += x * y
			i++
			return true
		})
		return true
	})
	return n, all
}
