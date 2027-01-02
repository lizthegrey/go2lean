// Package arrayptrarg gives all of an array behind a pointer, p[:], to a call
// with other arguments: the call writes it, or only reads it.
package arrayptrarg

import "encoding/binary"

type state struct{ n int }

//lean:requires s != nil && len(tab) == 4
//lean:ensures len(tab) == 4 && tab[0] == k && tab[1] == old(tab[1]) && s.n == 1
func (s *state) run(k byte, tab []byte) {
	tab[0] = k
	s.n = 1
}

//lean:requires 0 <= i && i < len(tab)
//lean:ensures r == tab[i]
func at(tab []byte, i int) (r byte) { return tab[i] }

// Param writes the array of a parameter.
//
//lean:requires s != nil && p != nil && len(*p) == 4
//lean:ensures p[0] == 5 && p[1] == old(p[1]) && s.n == 1
func Param(s *state, p *[4]byte) { s.run(5, p[:]) }

// Local writes the array of a new local.
//
//lean:requires s != nil
//lean:ensures r == 6
func Local(s *state) (r byte) {
	t := new([4]byte)
	s.run(6, t[:])
	return t[0]
}

// Read reads the array, then writes it.
//
//lean:requires s != nil && p != nil && len(*p) == 4
//lean:ensures r == old(p[0]) && p[0] == 7
func Read(s *state, p *[4]byte) (r byte) {
	r = at(p[:], 0)
	s.run(7, p[:])
	return r
}

//lean:requires len(b) == 4
//lean:ensures len(b) == 4
func put(b []byte, x uint16) { binary.LittleEndian.PutUint16(b[1:], x) }

// Put gives the array to a call that writes it with encoding/binary.
//
//lean:requires p != nil && len(*p) == 4
//lean:ensures p != nil && len(*p) == 4
func Put(p *[4]byte) { put(p[:], 7) }
