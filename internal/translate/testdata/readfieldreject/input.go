package readfieldreject

import "unsafe"

type reader struct {
	in  []byte //lean:reads
	off int
	val uint64
}

type marks struct {
	Open []byte    //lean:reads
	rows [][]byte  //lean:reads
	n    int       //lean:reads
	arg  []byte    //lean:reads src
	ok   []float64 //lean:reads
}

//lean:ensures true
func (b *reader) init(in []byte) {
	b.in = in
	b.off = len(in)
}

//lean:ensures true
func (b *reader) next() byte {
	if b.off > 0 && b.off <= len(b.in) {
		b.off--
		return b.in[b.off]
	}
	return 0
}

//lean:ensures true
func put(s []byte) { s[0] = 1 }

// Writes of the memory through another name, while the field can be read.

//lean:ensures true
func WriteSource(src []byte) byte {
	var r reader
	r.init(src)
	src[0] = 9
	return r.next()
}

//lean:ensures true
func WriteDirect(src []byte) byte {
	var r reader
	r.in = src[1:]
	put(src)
	return r.in[0]
}

//lean:ensures true
func WriteCopy(src []byte) byte {
	var r reader
	r.init(src)
	q := r
	clear(src)
	return q.next()
}

//lean:ensures true
func WriteSlice(src []byte) byte {
	r := make([]reader, 2)
	r[1].init(src)
	r[1].next()
	copy(src, "ab")
	return r[1].next()
}

//lean:ensures true
func WriteAfterSwap(src, other []byte) byte {
	var r, q reader
	r.init(src)
	q.init(other)
	r, q = q, r
	src[0] = 1
	return q.next()
}

//lean:ensures true
func WriteWhileNamed(src []byte) byte {
	var r reader
	r.init(src)
	v := r.in
	r.in = nil
	src[0] = 1
	return v[0]
}

//lean:ensures true
func both(r *reader, s []byte) byte {
	s[0] = 7
	return r.next()
}

//lean:ensures true
func WriteInCall(src []byte) byte {
	var r reader
	r.init(src)
	return both(&r, src)
}

//lean:ensures true
func newReader(src []byte) *reader {
	r := &reader{}
	r.init(src)
	return r
}

//lean:ensures true
func WriteResult(src []byte) byte {
	r := newReader(src)
	src[0] = 1
	return r.next()
}

type decoder struct {
	br  reader
	buf []byte
}

//lean:ensures true
func WriteOther(n int) byte {
	var d decoder
	d.buf = make([]byte, 5)
	d.br.init(d.buf)
	d.buf[4] = 9
	return d.br.next()
}

//lean:ensures true
func (d *decoder) start() { d.br.init(d.buf) }

//lean:ensures true
func (b *reader) writeToo(in []byte) {
	b.in = in
	in[0] = 1
}

// Writes through the field.

//lean:ensures true
func (b *reader) Set() { b.in[0] = 1 }

//lean:ensures true
func (b *reader) Inc() { b.in[0]++ }

//lean:ensures true
func (b *reader) Copy() { copy(b.in[1:], "a") }

//lean:ensures true
func (b *reader) Clear() { clear(b.in) }

//lean:ensures true
func (b *reader) Append() { b.in = append(b.in, 1) }

//lean:ensures true
func (b *reader) Call() { put(b.in) }

//lean:ensures true
func (b *reader) Swap() { b.in[0], b.in[1] = b.in[1], b.in[0] }

//lean:ensures true
func (b *reader) Name() {
	v := b.in[1:]
	v[0] = 1
}

//lean:ensures true
func (b *reader) Address() {
	p := &b.in[0]
	*p = 1
}

//lean:ensures true
func (b *reader) Give() []byte { return b.in }

type twin struct {
	in  []byte
	off int
	val uint64
}

//lean:ensures true
func (b *reader) Convert() { (*twin)(b).in[0] = 1 }

//lean:trusted
//lean:ensures true
func (b *reader) Trusted() { b.in[0] = 1 }

//lean:trusted
func (b *reader) StoreAt(i int) {
	*(*byte)(unsafe.Add(unsafe.Pointer(&b.in[0]), i)) = 1
}

//lean:trusted
func (b *reader) StoreData() {
	p := unsafe.SliceData(b.in)
	*p = 1
}

// Places where the pairs do not follow the field.

//lean:ensures true
func (b *reader) Reset(in []byte) { b.in = in }

//lean:ensures true
func NewReader(src []byte) *reader {
	r := &reader{}
	r.init(src)
	return r
}

//lean:ensures true
func Literal(src []byte) byte {
	var r reader
	f := func() byte { return r.next() }
	r.init(src)
	src[0] = 1
	return f()
}

//lean:ensures true
func Interface(src []byte) any {
	var r reader
	r.init(src)
	return r
}

//lean:ensures true
func Value(src []byte) byte {
	var r reader
	f := (*reader).init
	f(&r, src)
	return r.next()
}

var table = []byte{1, 2, 3}

//lean:ensures true
func Global() byte {
	var r reader
	r.init(table)
	return r.next()
}

type item struct{ n int }

func (t *item) set() { t.n = 9 }

type rows struct {
	items   []item
	readers []reader
}

// Items and Readers write an element that has a second name, x. That a struct has a
// //lean:reads field says nothing of its own place.
//
//lean:ensures true
func (s *rows) Items() int {
	x := s.items
	s.items[0].set()
	return x[0].n
}

//lean:ensures true
func (s *rows) Readers() int {
	x := s.readers
	s.readers[0].in = nil
	return len(x[0].in)
}
