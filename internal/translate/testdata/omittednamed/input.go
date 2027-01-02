// Package omittednamed has structs with a field whose named type contains itself: Lean cannot
// define that type, and the model of the struct has the other fields (issue #1789).
package omittednamed

// A function type and a struct that name each other.
type handler func(p *parser, b []byte) (int, error)

type parser struct {
	h    handler
	mark int
}

// Skip reaches parser, and not handler.
//
//lean:requires p != nil && p.mark < 100
//lean:ensures p.mark == old(p.mark)+1
func Skip(p *parser) { p.mark++ }

// A named slice and two structs, one behind a pointer.
type edges []edge

func (e edges) Len() int { return len(e) }

type node struct {
	edges edges
	n     int
}

type edge struct {
	label byte
	node  *node
}

//lean:requires x != nil
//lean:ensures result == x.n
func Count(x *node) int { return x.n }

//lean:ensures result == e.label
func Label(e edge) byte { return e.label }

// The type is in a map, a slice, an array and a function type, and has another name.
type other = edges

type tree struct {
	a, b map[string]edges
	c    []other
	d    [2]*edges
	e    func(int) edges
	f    func(edges) int
	g    *item[edges]
	h, i int
	j, k edges
	root *node
	size int
}

//lean:ensures result.size == n
func Make(n int) tree { return tree{size: n} }

//lean:requires t.root != nil
//lean:ensures result == t.root.n
func Root(t tree) int { return Count(t.root) }

// A generic type.
type list[T any] []item[T]

type item[T any] struct {
	kids list[T]
	v    T
}

//lean:ensures result == x.v
func Value(x item[int]) int { return x.v }

// No function with a contract reaches idle: it translates too, without kids.
type idle struct {
	kids edges
	n    int
}

func (i idle) Get() int { return i.n }

// No function with a contract reaches bad, and it has an error: it is left out, as before.
type bad struct {
	edges
	n int
}

func (b bad) Get() int { return b.n }
