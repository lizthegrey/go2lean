// Package heapinnerreject has the uses of a //lean:heap node in a node that go2lean does not
// know (issue #1850). Each type has one.
package heapinnerreject

//lean:heap
type N struct {
	v    int
	next *N
}

func fresh[T any](p *T) *T { return new(T) }

func ref[T any](x T) *T { return &x }

//lean:heap
type L0 struct {
	root N
	len  int
}

// A copy of the node.
func F0(l *L0) int { n := l.root; return n.v }

//lean:heap
type L1 struct {
	root N
	len  int
}

// A write of the node.
func F1(l *L1) { l.root = N{v: 1} }

//lean:heap
type L2 struct {
	root N
	len  int
}

// A copy of the struct.
func F2(l *L2) int { m := *l; return m.len }

//lean:heap
type L3 struct {
	root N
	len  int
}

// A write of the struct.
func F3(l *L3) { *l = L3{} }

//lean:heap
type L4 struct {
	root N
	len  int
}

// A variable.
var x4 L4

//lean:heap
type L5 struct {
	root N
	len  int
}

// A slice.
func F5() []L5 { return nil }

//lean:heap
type L6 struct {
	root N
	len  int
}

// A literal with no type.
func F6() []*L6 { return []*L6{{len: 1}} }

//lean:heap
type L7 struct {
	root N
	len  int
}

// A literal that sets the node.
func F7() *L7 { return &L7{root: N{v: 1}} }

//lean:heap
type L8 struct {
	root N
	len  int
}

// A literal with no names.
func F8(n N) *L8 { return &L8{n, 1} }

//lean:heap
type L9 struct {
	root N
	len  int
}

// Another type with the same struct.
type D9 L9

//lean:heap
type L10 struct {
	root N
	len  int
}

// An alias.
type D10 = L10

//lean:heap
type L11 struct {
	root N
	len  int
}

// A field of another struct.
type D11 struct{ l L11 }

//lean:heap
type L12 struct {
	root N
	len  int
}

// A type argument.
func F12(l *L12) { fresh(l) }

//lean:heap
type L13 struct {
	root N
	len  int
}

// A range over an array in a loop variable.
func F13(l *L13) {
	for _, l.root = range []N{} {
	}
}

//lean:heap
type L14 struct {
	root N
	len  int
}

// A comparison.
func F14(l *L14) bool { return l.root == N{} }

//lean:heap
type L15 struct {
	root N
	len  int
}

// A value receiver.
func (l L15) F15() int { return l.len }

//lean:heap
type L16 struct {
	root N
	len  int
}

// New of Go 1.26 has a value, which is one here too.
func F16(l *L16) *L16 { return ref(*l) }

//lean:heap
type L17 struct {
	root N
	len  int
}

// A type switch.
func F17(x any) bool { _, ok := x.(L17); return ok }

//lean:heap
type Embeds struct{ N }

//lean:heap
type Deep struct{ l Good }

//lean:heap
type Good struct{ root N }
