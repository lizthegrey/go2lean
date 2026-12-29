// Package arrayptrpart has parts of an array behind a pointer that owns it:
// p[i:j] and h.buf[i:j]. copy and clear write a part, and a call that does not
// keep a part reads it.
package arrayptrpart

import "encoding/binary"

// Hash has an array that a method fills.
type Hash struct {
	buf  [4]byte
	used int
}

// Fill writes the end of the array: the elements before it stay.
//
//lean:requires h != nil && len(h.buf) == 4 && h.used == 1 && len(in) == 2
//lean:ensures h.used == 2 && h.buf[0] == old(h.buf[0]) && h.buf[1] == in[0] && h.buf[2] == in[1] && h.buf[3] == old(h.buf[3])
func (h *Hash) Fill(in []byte) { h.used = copy(h.buf[h.used:], in) }

// Zero writes the middle of the array.
//
//lean:requires p != nil && len(*p) == 4
//lean:ensures p[0] == old(p[0]) && p[1] == 0 && p[2] == 0 && p[3] == old(p[3])
func Zero(p *[4]byte) { clear(p[1:3]) }

//lean:requires len(s) > 0
//lean:ensures r == s[0]
func first(s []byte) (r byte) { return s[0] }

// Read reads a part before and after a write.
//
//lean:requires p != nil && len(*p) == 4
//lean:ensures a == old(p[1]) && b == 7
func Read(p *[4]byte) (a, b byte) {
	a = first(p[1:3])
	p[1] = 7
	return a, first(p[1:3])
}

// Word reads the bytes at i in a function that writes.
//
//lean:requires v != nil && len(*v) == 1 && (buf == nil || len(*buf) == 16) && 0 <= i && i <= 12
//lean:ensures buf == nil ==> v[0] == old(v[0])
func Word(v *[1]uint32, buf *[16]byte, i int) {
	if buf != nil {
		v[0] += binary.LittleEndian.Uint32(buf[i:])
	}
}

// Mixer has the two arrays that Word gets.
type Mixer struct {
	v   [1]uint32
	buf [16]byte
}

// Mix gives Word two addresses: Word writes behind the first and only reads
// behind the second.
//
//lean:requires m != nil && len(m.v) == 1 && len(m.buf) == 16
//lean:ensures len(m.buf) == 16 && m.buf[3] == old(m.buf[3])
func (m *Mixer) Mix() { Word(&m.v, &m.buf, 4) }

// Field reads a part of an array field.
//
//lean:requires h != nil && len(h.buf) == 4 && 0 <= i && i < 4
//lean:ensures r == old(h.buf[i]) && h.used == i
func (h *Hash) Field(i int) (r byte) {
	h.used = i
	return first(h.buf[i:])
}

// Text converts all of the array.
//
//lean:requires p != nil && len(*p) == 4
//lean:ensures len(r) == 4 && r[0] == 65 && r[1] == old(p[1])
func Text(p *[4]byte) (r string) {
	p[0] = 'A'
	return string(p[:])
}

// Start writes the first elements of the array.
//
//lean:requires p != nil && len(*p) == 4 && len(in) == 3
//lean:ensures p != nil && len(*p) == 4 && p[0] == in[0] && p[1] == in[1] && p[2] == old(p[2]) && p[3] == old(p[3])
func Start(p *[4]byte, in []byte) { copy(p[:2], in) }

// After reads the element after the part.
//
//lean:requires len(in) == 3
//lean:ensures r == 0
func After(in []byte) (r byte) {
	p := new([4]byte)
	Start(p, in)
	return p[2]
}
