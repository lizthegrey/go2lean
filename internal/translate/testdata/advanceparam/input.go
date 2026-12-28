// Package advanceparam advances a parameter that it only reads, in a function
// that writes other memory.
package advanceparam

type Writer struct {
	buf []byte
	n   int
}

func size(a []byte) int { return len(a) }

// Add copies a to the buffer, a byte at a time. In a contract, a is the
// argument, and in an invariant it is what is left of it.
//
//lean:requires w != nil && 0 <= w.n && w.n <= len(w.buf) && len(a) <= len(w.buf)-w.n
//lean:ensures w != nil && w.n == old(w.n)+len(a)
func (w *Writer) Add(a []byte) {
	//lean:invariant w != nil && len(w.buf) == len(old(w.buf)) && 0 <= w.n && len(a) <= len(w.buf)-w.n && w.n+len(a) == old(w.n)+len(old(a))
	//lean:decreases len(a)
	for len(a) > 0 {
		w.buf[w.n] = a[0]
		w.n++
		a = a[1:]
	}
}

// Split reads a and parts of it, also after the assignment.
func (w *Writer) Split(a []byte) {
	n := copy(w.buf, a)
	a = a[n:]
	w.buf = append(w.buf, a[:size(a)/2]...)
	w.n = size(a) + size(a[:0])
}
