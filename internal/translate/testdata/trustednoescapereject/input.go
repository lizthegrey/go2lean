// Package trustednoescapereject calls functions with no body from trusted
// functions. Each can keep an argument: it has no //go:noescape line, or the
// line says nothing of the memory in the argument.
package trustednoescapereject

import (
	"sync"
	"unsafe"
)

type box struct {
	s []byte
	n int
}

var pool sync.Pool

var last []byte

var lastNames []string

// keep has no //go:noescape line.
func keep(dst []byte)

//lean:trusted
func Keep(dst []byte) { keep(dst) }

// apart has a //go:noescape line that is not its own.
//go:noescape

func apart(dst []byte)

//lean:trusted
func Apart(dst []byte) { apart(dst) }

// inner can put b.s in last.
//
//go:noescape
func inner(b *box)

//lean:trusted
func Inner(b *box) { inner(b) }

//go:noescape
func rows(a [][]byte)

//lean:trusted
func Rows(a [][]byte) { rows(a) }

//go:noescape
func names(a []string)

//lean:trusted
func Names(a []string) { names(a) }

// number gets the address as a number.
//
//go:noescape
func number(p uintptr)

//lean:trusted
func Number(dst []byte) { number(uintptr(unsafe.Pointer(&dst[0]))) }

//go:noescape
func pointer(p unsafe.Pointer)

//lean:trusted
func Pointer(dst []byte) { pointer(unsafe.Pointer(&dst[0])) }

//go:noescape
func plain(dst []byte)

// Both keeps dst itself.
//
//lean:trusted
func Both(dst []byte) {
	plain(dst)
	pool.Put(dst)
}

// ByValue gives the memory in a struct to code that writes it: the model does
// not give b back.
//
//lean:trusted
func ByValue(b box) { plain(b.s) }

// lend has no //go:noescape line.
func lend(p *[4]int)

type arr struct{ a [4]int }

//lean:trusted
//lean:requires p != nil
//lean:ensures p != nil
func Lend(p *[4]int) { lend(p) }

//lean:requires x != nil
//lean:ensures x != nil
func Lent(x *arr) { Lend(&x.a) }
