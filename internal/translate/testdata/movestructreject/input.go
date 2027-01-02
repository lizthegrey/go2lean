// Package movestructreject has structs of parameters that are not the only other name for
// the memory, or that get a new value (issue #1985).
package movestructreject

type table struct {
	opt []int
	n   int
}

type ctx struct {
	t        *table
	src, dst []int
}

func (h *ctx) run() {
	h.t.n++
	h.t.opt[0] = 1
	h.dst[0] = h.src[0]
}

func (h *ctx) cut() { h.dst = h.dst[1:] }

func (h *ctx) swap() { h.src, h.dst = h.dst, h.src }

func (h *ctx) share() { h.t.opt = h.dst }

func (h *ctx) part() []int { return h.dst[:1] }

// One slice in two fields.
func Twice(t *table, dst []int) {
	h := ctx{t: t, src: dst, dst: dst}
	h.run()
}

// A method gives the field a new value.
func Cut(t *table, src, dst []int) int {
	h := ctx{t: t, src: src, dst: dst}
	h.cut()
	h.run()
	return dst[1]
}

func Swap(t *table, src, dst []int) {
	h := ctx{t: t, src: src, dst: dst}
	h.swap()
	h.run()
}

func NewTable(t *table, src, dst []int) int {
	h := ctx{t: t, src: src, dst: dst}
	t = &table{opt: []int{1}}
	h.run()
	return t.n
}

// Another name for a part of the memory, before and after the literal.
func NameBefore(t *table, src, dst []int) int {
	o := t.opt
	h := ctx{t: t, src: src, dst: dst}
	h.run()
	return o[0]
}

func NameAfter(t *table, src, dst []int) int {
	h := ctx{t: t, src: src, dst: dst}
	o := h.part()
	h.run()
	return o[0]
}

func Share(t *table, src, dst []int) int {
	h := ctx{t: t, src: src, dst: dst}
	h.share()
	h.dst[0] = 5
	return t.opt[0]
}

// A copy of the struct.
func Copy(t *table, src, dst []int) {
	h := ctx{t: t, src: src, dst: dst}
	g := h
	g.run()
	h.run()
}

// The literal does not run before each statement after it.
func Defer(t *table, src, dst []int) {
	h := ctx{t: t, src: src, dst: dst}
	defer h.run()
	t.n = 3
}

func Lit(t *table, src, dst []int) {
	h := ctx{t: t, src: src, dst: dst}
	f := func() { h.t.n++ }
	f()
	t.n++
}
