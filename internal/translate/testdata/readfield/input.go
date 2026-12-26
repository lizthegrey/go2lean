package readfield

import (
	"encoding/binary"
	"errors"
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
