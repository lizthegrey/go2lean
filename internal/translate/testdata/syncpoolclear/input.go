package syncpoolclear

import "sync"

var ask, answer sync.Pool

func Ask() {
	t := new([2]int)
	ask.Put(t)
}

func sum(a []int) int { return a[0] + a[1] }

// Summed gives the table to a function that only reads it, in the place of clear.
//
//lean:requires p != nil
//lean:ensures result
func Summed(p *int) bool {
	x := *p
	Ask()
	t, ok := answer.Get().(*[2]int)
	if !ok {
		t = new([2]int)
	}
	sum(t[:])
	return t[0] != 7 || *p == x
}

// Part clears one of the two elements.
//
//lean:requires p != nil
//lean:ensures result
func Part(p *int) bool {
	x := *p
	Ask()
	t, ok := answer.Get().(*[2]int)
	if !ok {
		t = new([2]int)
	}
	clear(t[:1])
	return t[1] != 7 || *p == x
}

// Other clears another table.
//
//lean:requires p != nil
//lean:ensures result
func Other(p *int) bool {
	x := *p
	Ask()
	u := new([2]int)
	t, ok := answer.Get().(*[2]int)
	if !ok {
		t = new([2]int)
	}
	clear(u[:])
	return t[0] != 7 || *p == x
}
