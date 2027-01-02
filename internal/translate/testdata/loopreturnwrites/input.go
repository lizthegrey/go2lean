package p

import (
	"bufio"
	"strings"
)

// A return in a loop of a function that writes a parameter. The code can write
// the parameter just before the return, so the invariants of the user hold
// only until the return.

//lean:requires p != nil
//lean:ensures result ==> 0 <= *p && *p < len(s) && s[*p] == x
func Find(s []int, x int, p *int) bool {
	//lean:invariant 0 <= i && i <= len(s) && p != nil && *p == old(*p)
	//lean:decreases len(s) - i
	for i := 0; i < len(s); i++ {
		if s[i] == x {
			*p = i
			return true
		}
	}
	return false
}

//lean:requires p != nil
//lean:ensures result ==> 0 <= *p && *p < len(s) && s[*p] == x
func FindRange(s []int, x int, p *int) bool {
	//lean:invariant p != nil && *p == old(*p)
	for i, v := range s {
		if v == x {
			*p = i
			return true
		}
	}
	return false
}

//lean:requires p != nil
//lean:ensures result ==> *p == 1
func HasEmptyLine(s string, p *int) bool {
	sc := bufio.NewScanner(strings.NewReader(s))
	//lean:invariant p != nil && *p == old(*p)
	for sc.Scan() {
		if sc.Text() == "" {
			*p = 1
			return true
		}
	}
	return false
}

// A return in a nested loop ends both, and one with no result gives the
// parameter only.
//
//lean:requires p != nil
//lean:ensures *p == old(*p) || *p == 1
func Nested(a, b []int, p *int) {
	//lean:invariant p != nil && *p == old(*p)
	for _, x := range a {
		//lean:invariant p != nil && *p == old(*p)
		for _, y := range b {
			if x == y {
				*p = 1
				return
			}
		}
	}
}

// A loop with no condition ends only at the return.
//
//lean:requires p != nil && n >= 0
//lean:ensures result == 0 && *p == 1
func Down(n int, p *int) int {
	//lean:invariant p != nil && n >= 0
	//lean:decreases n
	for {
		if n == 0 {
			*p = 1
			return n
		}
		n--
	}
}

// With no invariant of the user, the loop still says that it has not returned
// before the end of a pass.
//
//lean:ensures result && p != nil ==> *p == 1
func Mark(s []int, p *int) bool {
	for _, v := range s {
		if v == 0 {
			if p != nil {
				*p = 1
			}
			return true
		}
	}
	return false
}

// Two loops: the first one has no return, so its invariant holds after it.
//
//lean:requires p != nil
//lean:ensures result ==> *p == 1
func Second(a, b []int, p *int) bool {
	n := 0
	//lean:invariant p != nil && *p == old(*p) && n >= 0
	for range a {
		n = 1
	}
	//lean:invariant p != nil && n >= 0
	for _, v := range b {
		if v == n {
			*p = 1
			return true
		}
	}
	return false
}
