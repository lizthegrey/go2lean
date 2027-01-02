// Package condcalls has calls that write an argument in the condition of a loop, and beside &&
// and || (issue #1566). go2lean rewrites each to statements before its analyses.
package condcalls

type Iter struct {
	xs []int
	i  int
}

//lean:requires t != nil && 0 <= t.i && t.i <= len(t.xs)
//lean:ensures t != nil && len(t.xs) == old(len(t.xs)) && result == (old(t.i) < len(t.xs))
//lean:ensures result ==> t.i == old(t.i)+1
//lean:ensures !result ==> t.i == old(t.i)
func (t *Iter) Next() bool {
	if t.i < len(t.xs) {
		t.i++
		return true
	}
	return false
}

// Upto has a call in the right side of the condition.
//
//lean:requires t != nil && t.i == 0
//lean:ensures 0 <= result && result <= 5
func Upto(t *Iter) int {
	n := 0
	//lean:invariant t != nil && 0 <= t.i && t.i <= len(t.xs) && 0 <= n && n <= 5
	//lean:decreases 5 - n
	for n < 5 && t.Next() {
		n++
	}
	return n
}

// Skip has a post statement, a continue and a return.
//
//lean:requires t != nil && t.i == 0
//lean:ensures result >= 0
func Skip(t *Iter, k int) int {
	//lean:invariant t != nil && 0 <= t.i && t.i <= len(t.xs) && 0 <= i && i <= t.i
	//lean:decreases len(t.xs) - t.i
	for i := 0; t.Next(); i++ {
		if i == k {
			continue
		}
		if i > 9 {
			return i
		}
	}
	return 0
}

//lean:requires t != nil && t.i == 0
//lean:ensures result == (b && len(t.xs) > 0)
func And(b bool, t *Iter) bool { return b && t.Next() }

//lean:requires t != nil && t.i == 0
//lean:ensures result == (b || len(t.xs) == 0)
func NotAnd(b bool, t *Iter) bool { return !(!b && t.Next()) }

// Else has an else, and an if with its own condition in it.
//
//lean:requires t != nil && t.i == 0
//lean:ensures 1 <= result && result <= 3
func Else(t *Iter, k int) int {
	x := 0
	if k == 0 || t.Next() {
		x = 1
	} else if k == 1 && !t.Next() {
		x = 2
	} else {
		x = 3
	}
	return x
}

// Left reads what the call writes. Go makes the left side first.
//
//lean:requires t != nil && t.i == 0
//lean:ensures result == (len(t.xs) > 0)
func Left(t *Iter) bool {
	if t.Next() && t.i == 1 {
		return true
	}
	return false
}

// Long makes a call only for some values of the first two.
//
//lean:requires t != nil && 0 <= t.i && t.i <= len(t.xs)
func Long(t *Iter, a, b bool) int {
	n := 0
	//lean:invariant t != nil && 0 <= t.i && t.i <= len(t.xs) && 0 <= n && n <= 7
	//lean:decreases 7 - n
	for (a || t.Next()) && (b || !t.Next() || t.Next()) && n < 7 {
		n++
	}
	return n
}

// Not has the calls below !.
//
//lean:requires t != nil && t.i == 0 && 0 <= k && k < 9
//lean:ensures result <= k
func Not(t *Iter, k int) int {
	n := 0
	//lean:invariant t != nil && 0 <= t.i && t.i <= len(t.xs) && 0 <= n && n <= k
	//lean:decreases k - n
	for !(n >= k || !t.Next()) {
		n++
	}
	return n
}

// Other reads another variable, which can have the same memory.
//
//lean:requires t != nil && u != nil && 0 <= t.i && t.i <= len(t.xs)
func Other(t, u *Iter) int {
	if t.Next() && u.i == 1 {
		return 1
	}
	return 0
}

// Inside has the conditions in other statements, and an if with its own variable.
//
//lean:requires t != nil && 0 <= t.i && t.i <= len(t.xs)
func Inside(t *Iter, ks []int) int {
	n := 0
	//lean:invariant t != nil && 0 <= t.i && t.i <= len(t.xs)
	for _, k := range ks {
		switch {
		case k > 3:
			if k > 5 {
				if z := k % 7; z > 2 || t.Next() {
					n = z
				}
			}
		default:
			{
				if k > 1 && t.Next() {
					n = k
				}
			}
		}
	}
	return n
}

// Nested has such a condition in the body of a loop.
//
//lean:requires t != nil && 0 <= t.i && t.i <= len(t.xs)
//lean:ensures 0 <= result && result <= 4
func Nested(t *Iter, b bool) int {
	n := 0
	//lean:invariant t != nil && 0 <= t.i && t.i <= len(t.xs) && 0 <= n && n <= 4
	//lean:decreases 4 - n
	for n < 4 {
		if b && t.Next() {
			return n
		}
		n++
	}
	return n
}

// Count knows at the end that the last call gave false.
//
//lean:requires t != nil && t.i == 0 && len(t.xs) < 1000
//lean:ensures result == len(t.xs)
func Count(t *Iter) int {
	n := 0
	//lean:invariant t != nil && 0 <= t.i && t.i <= len(t.xs) && n == t.i && len(t.xs) < 1000
	//lean:invariant ended() ==> t.i == len(t.xs)
	//lean:decreases len(t.xs) - t.i
	for t.Next() {
		n++
	}
	return n
}

var total int

// Add writes a package-level variable too.
//
//lean:requires t != nil
func (t *Iter) Add() bool {
	t.i++
	total++
	return t.i < 5
}

// State reads the variable that the call writes, also after another &&.
//
//lean:requires t != nil
func State(t *Iter) bool { return (t.Add() && total > 3) || total == 1 }

//lean:requires p != nil
func grow(p *int) bool {
	*p++
	return *p < 9
}

// Address reads a variable that the call writes through a pointer.
func Address(k int) int {
	x := k
	p := &x
	if grow(p) && x > 3 {
		return x
	}
	return -x
}

// Init has the condition in the statement before an if and a switch.
//
//lean:requires t != nil && 0 <= t.i && t.i <= len(t.xs)
func Init(t *Iter, b bool) int {
	if ok := b && t.Next(); ok {
		return 1
	}
	switch ok := b || t.Next(); {
	case ok:
		return 2
	}
	return 3
}

// Type has it before a type switch.
//
//lean:requires t != nil && 0 <= t.i && t.i <= len(t.xs)
func Type(t *Iter, b bool, v any) int {
	switch ok := b && t.Next(); x := v.(type) {
	case int:
		if ok {
			return x
		}
	}
	return 0
}
