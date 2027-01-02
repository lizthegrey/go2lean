// Package trustedasmpointers gives assembly a pointer to a struct that holds a
// slice, and promises that the assembly leaves the slice where it is.
package trustedasmpointers

type streams struct {
	n    int
	lits []byte
	tok  [8]byte
}

type encoder struct {
	streams
	level int
}

//go:noescape
func parse(s *streams, src []byte) int

// run calls the assembly.
//
//lean:trusted
//lean:same_pointers
//lean:requires e != nil && len(src) > 0
//lean:ensures e != nil && len(src) == len(old(src))
//lean:ensures len(e.lits) == len(old(e.lits)) && e.level == old(e.level)
func (e *encoder) run(src []byte) int { return parse(&e.streams, src) }

// fast is code with no contract that calls the same assembly.
func (e *encoder) fast(src []byte) { parse(&e.streams, src) }

// Direct is in assembly itself.
//
//go:noescape
//lean:trusted
//lean:same_pointers
//lean:requires s != nil
//lean:ensures s != nil && len(src) == len(old(src)) && len(s.lits) == len(old(s.lits))
func Direct(s *streams, src []byte) int

// Write writes src after the call: e.lits does not share its memory.
//
//lean:requires e != nil && len(src) > 0 && len(e.lits) > 0
//lean:ensures src[0] == 1 && len(e.lits) > 0
func Write(e *encoder, src []byte) {
	e.run(src)
	Direct(&e.streams, src)
	src[0] = 1
}
