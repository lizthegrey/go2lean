// Package syncpoolacquire has a Get of a sync.Pool that can show what the pool gave, in
// functions that can reach shared memory (issue #1924). Another goroutine can take the table
// of Ask, write *p and then Put a table in answer, with no data race.
package syncpoolacquire

import "sync"

var ask, answer sync.Pool

func Ask() {
	t := new([1]int)
	ask.Put(t)
}

//lean:ensures true
func Answered() bool {
	_, ok := answer.Get().(*[1]int)
	return ok
}

// Call has the Get in a function that it calls.
//
//lean:requires p != nil
//lean:ensures result
func Call(p *int) bool {
	x := *p
	Ask()
	return !Answered() || *p == x
}

// Direct clears the table, but then it uses ok.
//
//lean:requires p != nil
//lean:ensures result
func Direct(p *int) bool {
	x := *p
	Ask()
	t, ok := answer.Get().(*[1]int)
	if t == nil {
		t = new([1]int)
	}
	clear(t[:])
	return !ok || *p == x
}

// Contents reads the table before the clear.
//
//lean:requires len(p) > 0
//lean:ensures result
func Contents(p []int) bool {
	x := p[0]
	Ask()
	t, ok := answer.Get().(*[1]int)
	if !ok {
		t = new([1]int)
	}
	seen := t[0]
	clear(t[:])
	return seen != 7 || p[0] == x
}

// Element has an index that panics only if the pool gave nothing.
//
//lean:may_panic
//lean:requires p != nil && len(a) == 0
//lean:ensures result
func Element(p *int, a []int) bool {
	x := *p
	Ask()
	t, ok := answer.Get().(*[1]int)
	if !ok {
		t = &[1]int{a[0]}
	}
	clear(t[:])
	return *p == x
}

func table(q *sync.Pool) *[1]int {
	if t, ok := q.Get().(*[1]int); ok {
		return t
	}
	return new([1]int)
}

// Getter reads the table of a function that gives one.
//
//lean:requires p != nil
//lean:ensures result
func Getter(p *int) bool {
	x := *p
	Ask()
	t := table(&answer)
	return t[0] != 7 || *p == x
}
