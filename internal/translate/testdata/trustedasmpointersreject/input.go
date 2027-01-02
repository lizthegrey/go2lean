// Package trustedasmpointersreject has assembly that gets a slice in the memory
// of an argument, with no promise about it that go2lean can use.
package trustedasmpointersreject

type streams struct {
	n    int
	lits []byte
	tok  [8]byte
}

//go:noescape
func noLine(s *streams, src []byte) int

// NoLine does not have the line.
//
//lean:trusted
func NoLine(s *streams, src []byte) int { return noLine(s, src) }

func escapes(s *streams, src []byte) int

// Escapes calls assembly with no //go:noescape line.
//
//lean:trusted
//lean:same_pointers
func Escapes(s *streams, src []byte) int { return escapes(s, src) }

//go:noescape
func gives(s *streams) []byte

// Gives calls assembly that gives a slice back.
//
//lean:trusted
//lean:same_pointers
func Gives(s *streams) []byte { return gives(s) }

//go:noescape
func leaves(s *streams, src []byte) int

// Stores keeps src itself.
//
//lean:trusted
//lean:same_pointers
func Stores(s *streams, src []byte) int {
	n := leaves(s, src)
	s.lits = src
	return n
}

//go:noescape
func shared(s *streams, src []byte) int

// Shared makes the promise for its own calls only.
//
//lean:trusted
//lean:same_pointers
//lean:requires s != nil && len(src) > 0
func Shared(s *streams, src []byte) int { return shared(s, src) }

// Other calls the same assembly, and promises nothing.
//
//lean:trusted
func Other(s *streams) int { return shared(s, nil) }

type node struct {
	next *node
	kids map[int][]byte
}

//go:noescape
func deep(n *node) int

// Deep gives the assembly a map.
//
//lean:trusted
//lean:same_pointers
func Deep(n *node) int { return deep(n) }

// Proved has a body that go2lean translates.
//
//lean:same_pointers
func Proved(s *streams) { s.n = 1 }

type counter struct{ n int }

// NoAssembly calls none.
//
//lean:trusted
//lean:same_pointers
func NoAssembly(c *counter) { c.n = 1 }

type ring struct {
	n    int
	data []byte
}

//go:noescape
func (r *ring) reset(n int)

type resetter interface{ reset(n int) }

var count int

// Later writes count after it returns.
//
//lean:trusted
func (r *ring) Later() { go func() { count++ }() }

// Interface calls the assembly through an interface too, where the line does not count: so
// the assembly can call Later.
//
//lean:trusted
//lean:same_pointers
func Interface() {
	x := &ring{}
	x.reset(1)
	var y resetter = x
	y.reset(1)
}

// Static calls it only by name, so it has no error.
//
//lean:trusted
//lean:same_pointers
func Static() {
	x := &ring{}
	x.reset(1)
}

// Names gives the line an argument.
//
//lean:trusted
//lean:same_pointers s
func Names(s *streams, src []byte) int { return leaves(s, src) }
