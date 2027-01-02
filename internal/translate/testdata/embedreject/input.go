// Package embedreject has embedded fields that a named field cannot replace, and
// two names for the memory of a promoted field.
package embedreject

import "fmt"

type plain struct{ n, m int }

type outer struct {
	k int
	plain
}

func two(p *plain, n *int) int {
	p.n = 1
	*n = 2
	return p.n
}

// Overlap gives one field two times.
func Overlap(o *outer) int { return two(&o.plain, &o.n) }

type slices struct{ b []byte }

type holdsSlices struct{ slices }

// Copy writes the memory of a promoted slice through a copy.
func Copy(o *holdsSlices) byte {
	c := o.slices
	c.b[0] = 1
	return o.b[0]
}

var calls int

type loud struct{ n int }

func (loud) String() string { calls++; return "loud" }

type hasLoud struct{ L loud }

type embedsLoud struct {
	hasLoud
	n int
}

// Print calls loud.String: package reflect lets fmt read an exported field of an
// embedded struct.
func Print(e embedsLoud) string { return fmt.Sprint(e) }

type method struct{ n int }

func (m *method) Get() int { return m.n }

// embedsMethod has the methods of method too.
type embedsMethod struct{ method }

func Get(e *embedsMethod) int { return e.Get() }

type embedsPointer struct{ *plain }

func Pointer(e embedsPointer) int { return e.n }
