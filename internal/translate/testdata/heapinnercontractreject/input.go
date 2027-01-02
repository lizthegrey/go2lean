// Package heapinnercontractreject has contracts that read a //lean:heap node in a node as a
// value, or as the pointer that go2lean makes of it (issue #1850).
package heapinnercontractreject

//lean:heap
type N struct{ v int }

//lean:heap
type L struct {
	root N
	len  int
}

//lean:requires l != nil && m != nil
//lean:requires l.root == m.root
func Equal(l, m *L) int { return l.root.v }

//lean:requires l != nil && l.root != nil
func Pointer(l *L) int { return l.root.v }

//lean:requires l != nil && &l.root != nil
//lean:ensures old(l.root) == l.root
func Old(l *L) int { return l.root.v }

//lean:requires *l == *m
func Star(l, m *L) int { return l.root.v }

//lean:requires l != nil && &l.root != nil
//lean:ensures result == l.root.v
func Good(l *L) int { return l.root.v }
