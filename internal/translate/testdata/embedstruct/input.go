// Package embedstruct has structs that embed a struct with no methods: the
// embedded field has a name, and a promoted field is a field of it.
package embedstruct

type streams struct {
	n, pos int
	lits   []byte
}

type encoder struct {
	streams
	level int
}

type outer struct {
	encoder
	pos int
}

// add writes the embedded struct only.
//
//lean:requires s != nil
//lean:ensures s.n == v && s.pos == old(s.pos)
func add(s *streams, v int) { s.n = v }

// Run gives the embedded struct to a function, and reads what it wrote.
//
//lean:requires e != nil
//lean:ensures r == v && e.n == v && e.streams.n == v && e.level == old(e.level)
func Run(e *encoder, v int) (r int) {
	add(&e.streams, v)
	return e.n
}

// Lits writes a slice of the embedded struct.
//
//lean:requires e != nil && len(e.lits) > 0
//lean:ensures e.lits[0] == 4
func Lits(e *encoder) { e.lits[0] = 4 }

// Shadow has two fields pos: o.pos is that of outer.
//
//lean:requires o != nil
//lean:ensures o.pos == 1 && o.streams.pos == old(o.streams.pos) && o.n == 2
func Shadow(o *outer) {
	o.pos = 1
	o.n = 2
}

// Alias reads through a pointer to the embedded struct what a promoted field
// wrote.
//
//lean:requires e != nil
//lean:ensures r == 1
func Alias(e *encoder) (r int) {
	p := &e.streams
	e.n = 1
	return p.n
}

// Literal makes the value with the name of the type.
//
//lean:ensures r == v
func Literal(v int) (r int) {
	e := encoder{streams: streams{n: v}, level: 1}
	return e.n
}

// Generic embeds in a generic struct.
type Generic[T any] struct {
	streams
	v T
}

//lean:requires g != nil
//lean:ensures r == g.n
func N(g *Generic[int]) (r int) { return g.n }

type counter struct{ streams }

// Next has a promoted field and a result with no name in its contract.
//
//lean:requires c != nil && c.n < 100
//lean:ensures c != nil && result == old(c.n) && c.n == result+1
func (c *counter) Next() int {
	c.n++
	return c.n - 1
}
