// Package movestruct has parameters that move into a local struct (issue #1985). In Go the
// field and the parameter are one memory, and in the model the parameter moves.
package movestruct

type table struct {
	hash [4]uint32
	opt  []int
	n    int
}

type ctx struct {
	t        *table
	src, dst []byte
	pos      int
}

//lean:requires h != nil && h.t != nil && len(h.t.hash) == 4 && len(h.src) > 0 && len(h.dst) > 0
//lean:ensures h != nil && h.t != nil && len(h.t.hash) == 4 && h.t.n == old(h.t.n) && h.t.hash[0] == 7
//lean:ensures len(h.dst) == len(old(h.dst)) && h.dst[0] == old(h.src[0])
//lean:ensures result == 1
func (h *ctx) run() int {
	h.t.hash[0] = 7
	h.dst[0] = h.src[0]
	h.pos++
	return 1
}

// Compress gives the caller t and dst back, and only reads src.
//
//lean:requires t != nil && len(t.hash) == 4
//lean:ensures t != nil && len(t.hash) == 4 && t.n == 3 && len(dst) == len(old(dst))
//lean:ensures len(src) == 0 || len(dst) == 0 || result == 1 && t.hash[0] == 7 && dst[0] == src[0]
func (t *table) Compress(src, dst []byte) int {
	t.n = 3
	if len(src) == 0 || len(dst) == 0 {
		return 0
	}
	h := ctx{t: t, src: src, dst: dst}
	if t.opt == nil {
		t.opt = make([]int, 2)
	}
	return h.run()
}

// Both names, before and after the call, and an early return.
//
//lean:may_panic
func Both(t *table, src, dst []byte) (r int) {
	h := ctx{t, src, dst, 1}
	t.n++
	h.t.n++
	if len(src) == 0 {
		return
	}
	r = h.run()
	dst[1] = h.src[0]
	t.opt = append(t.opt, h.pos)
	work(&h, t.n)
	for i := range dst {
		h.dst[i] = src[0]
	}
	return r + copy(dst, src)
}

//lean:may_panic
func work(h *ctx, n int) {
	h.pos = n
	h.t.n = n + len(h.dst)
}

// No code writes the memory of src, so the caller keeps it.
//
//lean:may_panic
func Sum(t *table, src []byte) int {
	h := ctx{t: t, src: src}
	t.n = 1
	return h.sum() + len(src)
}

//lean:may_panic
func (h *ctx) sum() int { return int(h.src[0]) + h.t.n }

// A copy of bytes in a called method moves no memory, so h.t and h.dst stay apart.
//
//lean:may_panic
func Put(t *table, src, dst []byte) int {
	h := ctx{t: t, src: src, dst: dst}
	h.t.n++
	return h.put()
}

//lean:may_panic
func (h *ctx) put() int {
	h.t.opt[0] = 1
	return copy(h.dst[1:], h.src)
}
