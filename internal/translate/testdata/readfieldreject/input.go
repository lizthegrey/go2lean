package readfieldreject

import (
	"fmt"
	"slices"
	"unsafe"
)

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

//lean:trusted
func (b *reader) StoreArray() {
	copy((*(*[4]byte)(unsafe.Pointer(&b.in[0])))[:], "abcd")
}

// Places where the pairs do not follow the field.

//lean:ensures true
func (b *reader) Reset(in []byte) { b.in = in }

// WriteAfterReset writes the memory after a call of another method that writes b.
//
//lean:requires len(src) > 0
//lean:ensures true
func WriteAfterReset(src []byte) byte {
	var b reader
	b.Reset(src)
	b.next()
	src[0] = 1
	return b.next()
}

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

func use(r reader) {}

//lean:ensures true
func Go(src []byte) {
	var r reader
	r.in = src
	go use(r)
}

//lean:ensures true
func Defer(src []byte) {
	var r reader
	r.in = src
	defer use(r)
	src[0] = 1
}

//lean:ensures true
func Send(src []byte, c chan reader) {
	var r reader
	r.in = src
	c <- r
}

//lean:ensures true
func Receive(c chan reader) byte { return (<-c).in[0] }

type box struct{ v any }

//lean:ensures true
func InLiteral(src []byte) box {
	var r reader
	r.in = src
	return box{r}
}

//lean:ensures true
func InKeyedLiteral(src []byte) box {
	var r reader
	r.in = src
	return box{v: r}
}

//lean:ensures true
func InSlice(src []byte) []any {
	var r reader
	r.in = src
	return []any{r}
}

func same[T any](x T) T { return x }

//lean:ensures true
func TypeArgument(src []byte) byte {
	var r reader
	r.in = src
	q := same(r)
	src[0] = 1
	return q.next()
}

//lean:ensures true
func Library(src []byte) string {
	var r reader
	r.in = src
	return fmt.Sprint(r)
}

//lean:ensures true
func Reversed(rs []reader) { slices.Reverse(rs) }

//lean:ensures true
func Panics(src []byte) {
	var r reader
	r.in = src
	panic(r)
}

type flag byte

func (f *flag) set() { *f = 1 }

type flags struct {
	in []flag //lean:reads
}

// Method writes an element: set gets its address.
//
//lean:ensures true
func (b *flags) Method() { b.in[0].set() }

func keepAll(xs ...[]byte) int { return len(xs) }

type sink interface{ put(s []byte) int }

type memory struct{ n int }

func (m memory) put(s []byte) int { return len(s) }

func part(s []byte) []byte { return s[1:] }

// Arguments of functions that can write, keep or give back the elements.

//lean:ensures true
func (b *reader) Variadic() int { return keepAll(b.in) }

//lean:ensures true
func (b *reader) ViaInterface(s sink) int { return s.put(b.in) }

//lean:ensures true
func (b *reader) GivesBack() byte {
	v := part(b.in)
	v[0] = 1
	return b.in[1]
}

//lean:ensures true
func (b *reader) SortLibrary() { slices.Sort(b.in) }

//lean:ensures true
func (b *reader) ToNamed() named { return named(b.in) }

type named []byte

// The literal puts the memory of src in r, and the write comes after its call.
//
//lean:ensures true
func WriteAfterLiteral(src []byte) byte {
	var r reader
	f := func() { r.init(src) }
	f()
	src[0] = 1
	return r.next()
}

type setter interface{ set(in []byte) }

// This one is no error: a setter holds no pointer in the model, so it never calls set.
//
//lean:requires b != nil
//lean:ensures b != nil
func (b *reader) set(in []byte) { b.in = in }

//lean:ensures true
func UseSetter(s setter) {}

type putter interface{ put(b *reader, in []byte) }

type putIn struct{}

// A call of put through putter has no caller that go2lean sees.
//
//lean:requires b != nil
//lean:ensures b != nil
func (p putIn) put(b *reader, in []byte) { b.in = in }

func runLiteral(f func() byte) byte {
	if f == nil {
		return 0
	}
	return f()
}

// The literal has a copy of r, and go2lean does not follow its field there.
//
//lean:ensures true
func ReadInLiteral(src []byte) byte {
	var r reader
	r.init(src)
	return runLiteral(func() byte { return r.next() })
}

type readerAndTable struct {
	in    []byte //lean:reads
	off   int
	table []byte
}

func (r *readerAndTable) start(src []byte) { r.in, r.off = src, len(src) }

func (r *readerAndTable) step() {
	r.off--
	if len(r.table) > 0 {
		r.table[0] = 9
	}
}

// After the first step go2lean knows only that r has the memory of src, and step writes
// table, which is not a //lean:reads field.
//
//lean:ensures true
func WriteTable(src []byte) byte {
	r := new(readerAndTable)
	r.start(src)
	r.step()
	r.step()
	if len(src) > 0 {
		return src[0]
	}
	return 0
}

// mix reads p, and writes q.
//
//lean:trusted
//lean:reads p
//lean:requires len(p) == len(q)
//go:noescape
func mix(p, q []byte)

// The field is the argument that mix writes.
//
//lean:requires b != nil && len(b.in) == len(p)
//lean:ensures true
func (b *reader) mixInto(p []byte) { mix(p, b.in) }

// The write through src is seen through the field.
//
//lean:ensures true
func MixSource(src []byte) byte {
	var b reader
	b.init(src)
	mix(b.in, src)
	return b.next()
}

// The field promises that no call writes it, and mix only that the calls that its
// requires line permits do not. No proof shows that this one is permitted.
//
//lean:trusted
//lean:requires b != nil
//lean:ensures b != nil
func (b *reader) mixTrusted(q []byte) { mix(b.in, q) }
