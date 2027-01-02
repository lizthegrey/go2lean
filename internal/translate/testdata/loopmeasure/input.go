// Package loopmeasure has counting loops with no //lean:decreases line: go2lean supplies the
// measure (issue #1829).
package loopmeasure

type buf struct {
	b []int
	n int
}

//lean:requires true
//lean:ensures len(x) == old(len(x))
func Up(x []int) {
	//lean:invariant 0 <= i && len(x) == old(len(x))
	for i := 0; i < len(x); i++ {
		x[i] = 0
	}
}

//lean:ensures result == 0
func UpTo(n int) int {
	//lean:invariant 0 <= i
	for i := 0; i <= 10; i++ {
		_ = i
	}
	return 0
}

//lean:ensures true
func Down(x []int) int {
	s := 0
	//lean:invariant i < len(x)
	for i := len(x) - 1; i >= 0; i-- {
		s ^= x[i]
	}
	return s
}

//lean:requires n >= 0
//lean:ensures true
func DownTo(n int) {
	for i := n; i > 0; i-- {
	}
}

//lean:ensures true
func Field(b buf) int {
	s := 0
	//lean:invariant 0 <= i
	for i := 0; i < len(b.b); i++ {
		s ^= b.b[i]
	}
	return s
}

//lean:requires b != nil
//lean:ensures true
func Pointer(b *buf) int {
	s := 0
	for i := 0; i < b.n; i++ {
		s ^= i
	}
	return s
}

// The init is before the loop, and there is a break and a continue.
//
//lean:ensures true
func Before(x []int, k int) int {
	i := 0
	//lean:invariant 0 <= i
	for ; i < len(x); i++ {
		if x[i] == k {
			break
		}
		if x[i] < 0 {
			continue
		}
	}
	return i
}

// The line of the user goes first.
//
//lean:ensures true
func Own(n int) {
	//lean:decreases n - i + 5
	for i := 0; i < n; i++ {
	}
}

// A loop of a may_block function need not end, so it has no measure.
//
//lean:may_block
//lean:ensures true
func Blocks(n int) {
	for i := 0; i < n; i++ {
	}
}

// The measure has the value of a constant bound.
//
//lean:requires len(a) == 4
//lean:ensures true
func Array(a [4]int) int {
	s := 0
	//lean:invariant 0 <= i
	for i := 0; i < len(a); i++ {
		s ^= a[i]
	}
	return s
}

//lean:ensures true
func Float(n int) {
	for i := n; i < 1e3; i++ {
	}
}

// No contract uses this function, so it is left out, and the package needs no invariant for it.
func Unused(x []int) int {
	s := 0
	for i := 0; i < len(x); i++ {
		s ^= x[i]
	}
	return s
}

// A contract uses this one.
//
//lean:ensures true
func Uses(x []int) int { return used(len(x)) }

func used(n int) int {
	s := 0
	for i := 0; i < n; i++ {
		s ^= i
	}
	return s
}

// A condition with more parts.
//
//lean:ensures true
func And(a string) int {
	diff := 0
	//lean:invariant 0 <= i
	for i := 0; i < len(a) && diff == 0; i++ {
		diff = int(a[i])
	}
	return diff
}

// The step is in the body, and a break can leave before it.
//
//lean:ensures true
func While(x []int) int {
	i := 0
	//lean:invariant 0 <= i
	for i < len(x) && x[i] != 0 {
		if x[i] == 7 {
			break
		}
		i++
	}
	return i
}

// The part that counts is the last one.
//
//lean:ensures true
func Last(x []int, ok bool) int {
	i := len(x) - 1
	//lean:invariant i < len(x)
	for ok && (i >= 0) {
		ok = x[i] > 0
		i--
	}
	return i
}

// Another variable also counts.
//
//lean:ensures true
func TwoCounters(x []int) uint8 {
	i, n := 0, uint8(0)
	for i < len(x) {
		n++
		i++
	}
	return n
}

func (b *buf) has(i int) bool { return b != nil && i > 2 }

// A method in the condition that only reads.
//
//lean:requires b != nil
//lean:ensures result == 7
func Reads(b *buf) int {
	for i := 0; i < b.n && b.has(i); i++ {
	}
	return 7
}
