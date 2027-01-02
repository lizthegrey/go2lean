// Package elidedreject has literals of pointers with the type left out, where each rule for &T{…}
// applies (issue #1566).
package elidedreject

import "sync"

type T struct {
	kids []*T
	k    int
	mu   sync.Mutex
}

type B struct{ xs []int }

//lean:may_panic
func SameElement() int {
	xs := []*B{{xs: []int{1}}, {}}
	xs[1] = xs[0]
	xs[0].xs[0] = 5
	return xs[1].xs[0]
}

//lean:may_panic
func SharedSlice(s []int) int {
	xs := []*B{{xs: s}}
	xs[0].xs[0] = 5
	return s[0]
}

//lean:may_panic
func Cycle() bool {
	a := &T{k: 1}
	b := &T{kids: []*T{{kids: []*T{a}}}}
	a.kids = b.kids
	return len(a.kids[0].kids[0].kids) == 0
}

//lean:may_panic
func Unlock() int {
	xs := []*T{{k: 1}}
	xs[0].mu.Unlock()
	return 1
}
