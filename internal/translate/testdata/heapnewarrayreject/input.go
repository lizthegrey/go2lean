// Package heapnewarrayreject gives a slice of the array of a new heap node
// that is linked into the node of a parameter, through a helper function. The
// slice and the node name the same memory (issue #1185).
package heapnewarrayreject

//lean:heap
type N struct {
	arr  [8]byte
	next *N
}

func id(b []byte) []byte { return b[:4] }

func Call(h *N) []byte {
	t := &N{}
	h.next = t
	return id(t.arr[:])
}

func Local(h *N) []byte {
	t := &N{}
	h.next = t
	b := id(t.arr[:])
	return b
}

func Pointer(h *N) []byte {
	t := &N{}
	h.next = t
	p := &t.arr
	return id(p[:])
}
