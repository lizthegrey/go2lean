// Package w wraps the method of package f that puts the memory of its argument in a
// //lean:reads field. The pairs follow the field here too.
package w

import "example.com/depreads/f"

type Frame struct {
	r     f.Reader
	count int
}

//lean:requires w != nil
//lean:ensures w != nil && w.count == old(w.count)+1
func (w *Frame) Reset(in []byte) {
	w.r.Reset(in)
	w.count++
}

// Size writes in when nothing reads the field any more.
//
//lean:requires len(in) > 0
//lean:ensures result == old(len(in))
func Size(in []byte) int {
	var w Frame
	w.r.Reset(in)
	n := w.r.Len()
	in[0] = 1
	return n
}

type state struct{ n int }

//lean:requires s != nil
func (s *state) left() int { return s.n }

type Writer struct {
	w     Frame
	state state
}

// Size uses another field of w in the deferred call, so nothing there has the memory of in.
//
//lean:requires w != nil
func (w *Writer) Size() int {
	defer w.state.left()
	return w.w.r.Len()
}
