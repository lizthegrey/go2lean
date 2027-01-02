package syncpool

import (
	"bytes"
	"encoding/binary"
	"io"
	"slices"
	"sync"
	"unsafe"
)

var tables [2]sync.Pool

var words sync.Pool

// sum only reads the table.
func sum(b []byte) int {
	n := 0
	for _, x := range b {
		n += int(x)
	}
	return n
}

// Scan takes a table for each size. The contents are not known before clear.
//
//lean:ensures result == 0
func Scan(src []byte) int {
	switch {
	case len(src) > 1024:
		const sz, pool = 4096, 1
		t, ok := tables[pool].Get().(*[sz]byte)
		if !ok {
			t = &[sz]byte{}
		}
		clear(t[:])
		defer tables[pool].Put(t)
		return int(t[3])
	case len(src) > 0:
		t, _ := tables[0].Get().(*[64]byte)
		if t == nil {
			t = new([64]byte)
		}
		clear(t[:])
		r := int(t[len(src)&63])
		tables[0].Put(t)
		return r
	}
	return 0
}

// Sum gives a table to a function that does not keep it.
//
//lean:ensures true
func Sum() int {
	if t, ok := tables[0].Get().(*[64]byte); ok {
		defer tables[0].Put(t)
		return sum(t[:])
	}
	return 0
}

// table gives a table from p, or a new one.
func table[T any](p *sync.Pool) *T {
	if t, ok := p.Get().(*T); ok {
		return t
	}
	return new(T)
}

// First uses a function that gives a table.
//
//lean:ensures result == 7
func First() int {
	t := table[[16]int](&words)
	t[0] = 7
	r := t[0]
	words.Put(t)
	return r
}

// Same calls a function that gives a table, and can reach the memory of src. After the clear
// it cannot see what the pool gave, so the Get is no acquire, also after a Put.
//
//lean:requires len(src) > 0
//lean:ensures result
func Same(src []byte) bool {
	x := src[0]
	u := new([16]int)
	words.Put(u)
	t := table[[16]int](&words)
	clear(t[:])
	r := t[3] == 0 && src[0] == x
	words.Put(t)
	return r
}

// load reads a number at an offset: all of a table is numbers.
//
//lean:trusted
//lean:requires 0 <= i && i < len(b)
//lean:ensures result == b[i]
func load(b []byte, i int) byte { return *(*byte)(unsafe.Add(unsafe.Pointer(&b[0]), i)) }

var buffers sync.Pool

// read gives the table to a reader of the library, which does not keep it.
func read(r *bytes.Reader, b []byte) { io.ReadFull(r, b) }

// mix gives the table to functions of the library that write it and do not keep it.
func mix(b []byte) {
	binary.LittleEndian.PutUint32(b, 7)
	slices.Sort(b)
}

// total has an iterator over the table only for a loop.
func total(b []byte) (n int) {
	x := b
	for v := range slices.Values(x) {
		n += int(v)
	}
	return n
}

// FillBuffer gives the pool a table that read and mix have filled, and total has read.
func FillBuffer(r *bytes.Reader) {
	t := new([64]byte)
	read(r, t[:])
	mix(t[:])
	total(t[:])
	buffers.Put(t)
}

// Load gives a table to a trusted function that reads at an offset.
//
//lean:ensures result == 5
func Load() byte {
	t, ok := buffers.Get().(*[64]byte)
	if !ok {
		t = new([64]byte)
	}
	defer buffers.Put(t)
	t[2] = 5
	return load(t[:], 2)
}
