// Package trustedarraysize has //lean:trusted functions whose contracts read arrays. The
// contract is an axiom, and an array of the model can have a size that Go does not have. So
// the contract holds only for a call whose arrays have Go's size (issue #1263).
package trustedarraysize

type T struct {
	a [4]int
	n int
	m map[int][2]int
}

type N struct {
	t    *T
	rows [][3]int
}

type key [2]byte

//lean:heap
type node struct {
	a    [4]int
	next *node
}

type op struct{ f func(int) int }

var last [2]int

//lean:trusted
//lean:ensures len(t.a) == 4
func Field(t T) {}

//lean:trusted
//lean:ensures len(n.t.a) == 4
func Pointer(n N) {}

//lean:trusted
//lean:ensures forall i int :: 0 <= i && i < len(n.rows) ==> len(n.rows[i]) == 3
func Rows(n *N) {}

//lean:trusted
//lean:ensures len(r) == 4 && r == a
func Copy(a [4]int) (r [4]int) { return a }

//lean:trusted
//lean:ensures has(m, k) || r == 0
func Key(m map[key]int, k key) (r int) { return m[k] }

// Set writes p.a, so the contract says what its size is after the call.
//
//lean:trusted
//lean:ensures p != nil && len(p.a) == 4 && p.a[1] == 2
func Set(p *T) { p.a[1] = 2 }

//lean:trusted
//lean:ensures p != nil && len(p.a) == len(old(p.a)) && p.a[2] == 0
func Keep(p *T) { p.a[2] = 0 }

//lean:trusted
//lean:on_panic len(*p) == 4
func Panic(p *[4]int) { p[0] = 1; panic(1) }

//lean:trusted
//lean:ensures r == n.a
func Node(n *node) (r [4]int) { return n.a }

// Next does not write n.next, so the node is the one at the call.
//
//lean:trusted
//lean:requires n != nil && n.next != nil
//lean:ensures r == n.next.a
func Next(n *node) (r [4]int) { return n.next.a }

// Skip writes it, so the contract can read only the array of the node at the call.
//
//lean:trusted
//lean:requires n != nil && n.next != nil
//lean:ensures r == old(n.next.a)
func Skip(n *node) (r [4]int) {
	r = n.next.a
	n.next = n.next.next
	return r
}

// SetLast writes a variable that a contract reads.
//
//lean:ensures last[0] == x
func SetLast(x int) { last[0] = x }

//lean:trusted
//lean:ensures r == last
func Last() (r [2]int) { return last }

// Run reads an element of g for its function.
//
//lean:trusted
//lean:requires i < 2 && g[i].f != nil
//lean:ensures r == g[i].f(1)
func Run(g [2]op, i uint8) (r int) { return g[i].f(1) }

// The names of the parameters are those that a condition has for its own variables.
//
//lean:trusted
//lean:ensures len(i1) == 1 ==> len(i1[0]) == 4
func Names(i1 [][4]int) {}

//lean:trusted
//lean:ensures has(k1, i2) ==> len(k1[i2]) == 4
func MapNames(k1 map[int][4]int, i2 int) {}

// Len reads no array but g, and the size of g says which elements there are.
//
//lean:trusted
//lean:ensures i < 2 ==> r == len(g[i])
func Len(g [2][]int, i uint8) (r int) { return len(g[i&1]) }

// The condition is in a //lean:requires already.
//
//lean:trusted
//lean:requires i < 4 && len(a) == 4
//lean:ensures r == a[i]
func Has(a [4]int, i uint8) (r int) { return a[i] }

// Here too, with a condition that says more.
//
//lean:trusted
//lean:requires p != nil && len(p.a) == 4
//lean:ensures i < 4 ==> r == p.a[i]
func HasPointer(p *T, i uint8) (r int) { return p.a[i&3] }

// Here it is not: it is one of two.
//
//lean:trusted
//lean:requires len(a) == 4 || i < 4
//lean:ensures r == a[i]
func Or(a [4]int, i uint8) (r int) { return a[i&3] }

// These need no size: an element at a constant index, a number, a len that is a constant
// of the contract, the len of a slice, and a pointer that is nil.
//
//lean:trusted
//lean:ensures r == a[4-1] && s == t.n && len(t.m[1]) == 2 && len(n.rows) >= 0 && (p == nil || r == a[3])
func None(a [4]int, t T, n N, p *T) (r, s int) { return a[3], t.n }

// sum is a Lean function of the user, so it says itself what it needs of the array.
//
//lean:def a.data.toList.foldl (fun s x => s + x.toInt) 0
func sum(a [4]int) int { panic("spec") }

//lean:trusted
//lean:ensures r == sum(a)
func Sum(a [4]int) (r int) { return a[0] + a[1] + a[2] + a[3] }

// Local has a proof: go2lean knows the size of an array that it makes.
//
//lean:ensures r == 2
func Local() (r int) {
	var t T
	Field(t)
	Set(&t)
	b := Copy(t.a)
	return b[1]
}

// Param has a proof: its caller gives the size.
//
//lean:requires len(t.a) == 4
//lean:ensures r == t.a[2]
func Param(t T) (r int) {
	Field(t)
	b := Copy(t.a)
	return b[2]
}

// Unknown must have no proof: the model does not know the size of t.a.
//
//lean:ensures true
func Unknown(t T) { Field(t) }

//lean:ensures true
func Read(n *node) [4]int { return Node(n) }
