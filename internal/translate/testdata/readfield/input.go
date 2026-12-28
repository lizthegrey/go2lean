package readfield

import (
	"encoding/binary"
	"errors"
	"unsafe"
)

// A //lean:reads field shares its memory with the slice that it was set to: no
// code writes the elements through it.
type reader struct {
	in   []byte //lean:reads
	off  int
	bits uint64
}

//lean:requires b != nil
//lean:ensures b != nil && (result == nil ==> len(b.in) == len(in) && b.off == len(in))
func (b *reader) init(in []byte) error {
	if len(in) == 0 {
		return errors.New("empty")
	}
	b.in = in
	b.off = len(in)
	return nil
}

//lean:requires b != nil && 0 <= b.off && b.off <= len(b.in)
//lean:ensures b != nil && 0 <= b.off && b.off <= len(b.in)
func (b *reader) fill() {
	if b.off >= 8 {
		b.bits = binary.LittleEndian.Uint64(b.in[b.off-8:])
		b.off -= 8
		return
	}
	v := b.in[:b.off]
	//lean:invariant b != nil
	for _, c := range v {
		b.bits = b.bits<<8 | uint64(c)
	}
	b.off = 0
}

//lean:requires b != nil
//lean:ensures b != nil
func (b *reader) close() {
	b.in = nil
}

// Decode writes dst while the reader has src.
//
//lean:ensures len(dst) == len(old(dst))
func Decode(dst, src []byte) error {
	var br reader
	if err := br.init(src); err != nil {
		return err
	}
	//lean:invariant 0 <= br.off && br.off <= len(br.in)
	for i := range dst {
		br.fill()
		dst[i] = uint8(br.bits)
	}
	br.close()
	return nil
}

// Two gives each reader a part of src, and reads src too.
//
//lean:requires len(src) >= 8 && len(dst) > 0
//lean:ensures true
func Two(dst, src []byte) byte {
	br := make([]reader, 2)
	br[0].in = src[:4]
	br[1].in = src[4:]
	br[0].off, br[1].off = 1, 1
	dst[0] = br[0].in[0] + br[1].in[1]
	br[0].fill()
	return src[0]
}

type decoder struct {
	br    reader
	count int
}

//lean:requires d != nil
//lean:ensures d != nil
func (d *decoder) start(src []byte) error { return d.br.init(src) }

//lean:ensures true
func Nested(dst, src []byte) (n int) {
	var d decoder
	err := d.start(src)
	if err != nil || len(dst) == 0 {
		return 0
	}
	d.count = 2
	in, off := d.br.in, d.br.off
	dst[0] = 1
	d.br.off = 0
	if off > 0 && off <= len(in) {
		n = int(in[off-1])
	}
	return n + len(d.br.in)
}

// The reader is not read after the write.
//
//lean:requires len(src) > 0
//lean:ensures true
func Dead(src []byte) uint64 {
	var br reader
	if br.init(src) != nil {
		return 0
	}
	br.fill()
	n := br.bits
	src[0] = 1
	return n
}

//go:noescape
func sum(p *byte, n int) uint64

// add gives the elements to assembly: the line promises that it only reads them.
//
//lean:trusted
//lean:requires b != nil && len(b.in) > 0
//lean:ensures b != nil && len(b.in) == len(old(b.in)) && b.off == old(b.off)
func (b *reader) add() { b.bits = sum(&b.in[0], len(b.in)) }

// at reads at an offset.
//
//lean:trusted
//lean:requires b != nil && 0 <= i && i < len(b.in)
//lean:ensures result == b.in[i]
func (b *reader) at(i int) byte {
	return *(*byte)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(b.in)), i))
}

// First reads in after the assembly.
//
//lean:requires len(in) > 0
//lean:ensures result == in[0]
func First(in []byte) byte {
	b := &reader{}
	if b.init(in) != nil {
		return in[0]
	}
	b.add()
	return in[0]
}

// tail uses an element as a bound and as an index: these only read it.
//
//lean:requires b != nil && 1 < len(b.in) && int(b.in[0]) < len(dst)
//lean:ensures b != nil && result == int(dst[int(b.in[0])]) + len(dst) - int(b.in[0])
func (b *reader) tail(dst []byte) int {
	return int(dst[b.in[0]]) + len(dst[b.in[0]:])
}

// first reads an element through a local pointer.
//
//lean:requires b != nil && 0 < len(b.in)
//lean:ensures b != nil && result == b.in[0]
func (b *reader) first() byte {
	p := &b.in[0]
	return *p
}

// InLiteral puts the memory of src in r in a function literal. Only InLiteral can call
// the literal, so go2lean sees each caller.
//
//lean:requires 0 < len(src)
//lean:ensures result == src[0]
func InLiteral(src []byte) byte {
	var r reader
	f := func() { r.in = src }
	f()
	return r.in[0]
}

// FromLiteral gets r from a function literal that puts the memory of src in it. The
// function that go2lean makes of the literal gives that memory back, and only FromLiteral
// can call it.
//
//lean:requires 0 < len(src)
//lean:ensures result == src[0]
func FromLiteral(src []byte) byte {
	var calls byte
	f := func() reader {
		calls++
		var r reader
		r.in = src
		return r
	}
	r := f()
	return r.in[0]
}

func (b *reader) get() byte {
	if b.off > 0 && b.off <= len(b.in) {
		b.off--
		return b.in[b.off]
	}
	return 0
}

// FromNew calls get, which writes r. After that go2lean knows only that r has the memory
// of src, and the one field of r that can have it is in.
//
//lean:ensures true
func FromNew(dst, src []byte) byte {
	r := new(reader)
	if r.init(src) != nil {
		return 0
	}
	for i := range dst {
		dst[i] = r.get()
	}
	return r.get()
}

// Drop sets the field after a call that writes r. That writes no element of src, which is
// a second name for the memory.
//
//lean:requires 0 < len(src)
//lean:ensures result == src[0]
func Drop(src []byte) byte {
	r := new(reader)
	if r.init(src) != nil {
		return src[0]
	}
	r.get()
	r.in = nil
	return src[0]
}

//lean:requires len(rs) == 2
//lean:ensures len(rs) == 2
func rewind(rs []reader) { rs[0].off = 0 }

// Many has two readers of the same memory. The call of rewind writes rs, and each element
// has that memory only in a //lean:reads field.
//
//lean:ensures true
func Many(src []byte) byte {
	rs := make([]reader, 2)
	if rs[0].init(src) != nil {
		return 0
	}
	if rs[1].init(src) != nil {
		return 0
	}
	rs[0].get()
	rs[1].get()
	rewind(rs)
	return rs[1].get()
}

type bufReader struct {
	in  []byte //lean:reads
	buf []byte
	off int
}

//lean:requires b != nil
//lean:ensures b != nil && len(b.in) == len(in)
func (b *bufReader) init(in []byte) { b.in, b.off = in, len(in) }

//lean:requires b != nil
//lean:ensures b != nil
func (b *bufReader) step() {
	if b.off > 0 {
		b.off--
	}
}

// DropWithBuffer is Drop for a struct with another field that holds memory. After step
// go2lean does not know which of the two has the memory of src, but the assignment writes
// no element.
//
//lean:requires 0 < len(src)
//lean:ensures result == src[0]
func DropWithBuffer(src []byte) byte {
	b := new(bufReader)
	b.init(src)
	b.step()
	b.in = nil
	return src[0]
}

// scan reads p[:n]. Its line is only about the calls that its requires line permits.
//
//lean:trusted
//lean:reads p
//lean:requires 0 <= n && n <= len(p)
//go:noescape
func scan(p []byte, n int) uint64

// Scan gives the field to assembly that only reads it.
//
//lean:requires 0 < len(src)
//lean:ensures src[0] == old(src)[0]
func Scan(src []byte) uint64 {
	var b reader
	b.init(src)
	n := scan(b.in, len(src))
	return n + uint64(src[0]) + uint64(b.in[0])
}

// ScanPast breaks the requires line of scan, which can then write src. The model of
// that call can be an error that the contract does not permit, so this has no proof.
//
//lean:may_panic
//lean:requires 0 < len(src)
//lean:ensures src[0] == old(src)[0]
func ScanPast(src []byte) uint64 {
	var b reader
	b.init(src)
	return scan(b.in, len(src)+1)
}

type counts struct{ n [4]uint16 }

// index keeps a table in memory of its own next to the field.
type index struct {
	in    []byte //lean:reads
	first [4]uint16
	more  *counts
}

//lean:requires x != nil
//lean:ensures x != nil && len(x.in) == len(in) && (len(in) > 0 ==> x.in[0] == in[0])
func (x *index) init(in []byte) {
	x.in = in
	if x.more == nil {
		x.more = new(counts)
	}
	x.more.n = [4]uint16{}
}

// put writes the struct and another parameter.
//
//lean:requires x != nil && len(dst) > 0 && len(x.in) > 0
//lean:ensures x != nil && len(dst) == len(old(dst)) && dst[0] == old(x.in)[0]
func (x *index) put(dst []byte) {
	x.first = [4]uint16{1}
	dst[0] = x.in[0]
}

// Put is exported: a caller in another package can use it. After put, go2lean knows
// that only the field can have the memory of in.
//
//lean:requires x != nil && len(dst) > 0 && len(in) > 0
//lean:ensures len(dst) == len(old(dst)) && dst[0] == in[0]
func (x *index) Put(dst, in []byte) {
	x.init(in)
	x.put(dst)
}

type indexes struct {
	one index
	two *index
}

// Put gives the memory to the field of a struct in x.
//
//lean:requires x != nil && len(dst) > 0 && len(in) > 0
//lean:ensures len(dst) == len(old(dst))
func (x *indexes) Put(dst, in []byte, second bool) {
	if second {
		if x.two == nil {
			x.two = new(index)
		}
		x.two.Put(dst, in)
		return
	}
	x.one.Put(dst, in)
}
