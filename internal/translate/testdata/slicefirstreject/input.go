// Package slicefirstreject compares addresses where the model does not know the
// result, or cannot read an input (issue #1380).
package slicefirstreject

var set bool

var table, other = []int{1}, []int{1}

func init() { set = &table[0] == &other[0] }

//lean:ensures true
func Init() bool { return set }

// A contract.
//
//lean:requires len(a) > 0 && len(b) > 0
//lean:ensures result == (&a[0] == &b[0])
func Contract(a, b []int) bool { return &a[0] == &b[0] }

// Other elements than the first ones.
//
//lean:requires len(a) > 1 && len(b) > 1
//lean:ensures true
func Second(a, b []int) bool { return &a[1] == &b[1] }

// Elements of size zero can have one address.
//
//lean:requires len(a) > 0 && len(b) > 0
//lean:ensures true
func Zero(a, b []struct{}) bool { return &a[0] == &b[0] }

// NaN is not equal to itself.
//
//lean:requires len(a) > 0 && len(b) > 0
//lean:ensures true
func Floats(a, b []float64) bool { return &a[0] == &b[0] }

//lean:requires len(b) > 0
//lean:ensures true
func Array(a [2]int, b []int) bool { return &a[0] == &b[0] }

type data struct {
	//lean:reads
	b []byte
}

// The address stays, and code can write through it.
//
//lean:ensures true
func (d *data) Keep(b *byte) bool { return len(d.b) > 0 && &d.b[0] == b }

type same interface{ Same() bool }

type pair struct{ a, b []int }

func (p pair) Same() bool { return len(p.a) > 0 && len(p.b) > 0 && &p.a[0] == &p.b[0] }

// A call through an interface.
//
//lean:ensures true
func Iface(s same) bool { return s.Same() }
