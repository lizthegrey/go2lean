// Package inoutheapreject has calls that write an argument, in expressions of functions that use
// the heap, where the model has no order that is the one of Go (issue #1566).
package inoutheapreject

//lean:heap
type Node struct {
	N int
	S []int
}

type R struct {
	n  int
	xs []int
}

var total int

func (r *R) tick() int { r.n++; total++; return r.n }

//lean:may_panic
func (r *R) inc(n *Node) int { r.n++; n.N++; return r.n }

func one() int { total = 9; return 1 }

func bump(p *int) int { *p++; return *p }

//lean:may_panic
func State(r *R) int { return total + r.tick() }

//lean:may_panic
func Field(r *R, n *Node) int { return n.N + r.inc(n) }

//lean:may_panic
func Alias(r *R, n, m *Node) int { return r.inc(n) + m.N }

//lean:may_panic
func Right(r *R, n *Node) bool { return n.N > 1 && r.tick() > 1 }

//lean:may_panic
func Own(r *R, n *Node) int { total = 1; return r.n + r.tick() }

//lean:may_panic
func After(r *R) int { return one() + r.tick() }

//lean:may_panic
func Copy(r *R, n, m *Node) int { return m.S[0] + copy(n.S, r.xs) }

//lean:may_panic
func Place(n, m *Node) int { return m.N + bump(&n.N) }

//lean:may_panic
func Cond(r *R) int {
	//lean:decreases 3 - r.n
	for r.tick() < 3 {
	}
	return total
}

var arr [3]int

//lean:may_panic
func Array(xs []int) int {
	arr[0] = 1
	return 1 + copy(arr[:], xs)
}
