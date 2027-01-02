// Package omittednamedreject has the places that see a field whose named type contains itself,
// and the structs that the model leaves out for such a field (issue #1789).
package omittednamedreject

import (
	"fmt"
	"sync"
	"unsafe"
)

type edges map[string]edge

type edge struct {
	kids edges
	n    int
}

//lean:ensures true
func Read(e edge) int { return len(e.kids) }

//lean:ensures true
func Write(e *edge) { e.kids = nil }

//lean:ensures true
func NoKeys() edge { return edge{nil, 1} }

//lean:ensures true
func Key() edge { return edge{kids: nil} }

//lean:ensures len(e.kids) == 0
func Contract(e edge) int { return e.n }

//lean:ensures true
func Print(e edge) string { return fmt.Sprint(e) }

func id[T any](x T) T { return x }

//lean:ensures true
func Arg(e edge) int { return id(e).n }

//lean:trusted
//lean:ensures true
func trusted(e edge) int { return len(e.kids) }

//lean:ensures true
func Trusted(e edge) int { return trusted(e) }

type handler func(p *parser) int

type parser struct {
	h    handler
	mark int
}

//lean:ensures true
func Call(p *parser) int { return p.h(p) }

// A function that names the type reaches it.
type seq []seq

type useSeq struct {
	s seq
	n int
}

func mk() seq { return nil }

//lean:ensures true
func Infer(u useSeq) int { x := mk(); return len(x) + u.n }

// The type has a lock, a node or an unsafe.Pointer in it: the struct is left out.
type locks map[string]lock

type lock struct {
	kids locks
	mu   *sync.Mutex
}

type useLocks struct {
	l locks
	n int
}

//lean:ensures true
func Locks(u useLocks) int { return u.n }

//lean:heap
type node struct {
	next *node
	v    int
}

type nodes map[string]holder

type holder struct {
	kids nodes
	p    *node
}

type useNodes struct {
	l nodes
	n int
}

//lean:ensures true
func Nodes(u useNodes) int { return u.n }

type raws map[string]raw

type raw struct {
	kids raws
	p    unsafe.Pointer
}

type useRaws struct {
	l raws
	n int
}

//lean:ensures true
func Raws(u useRaws) int { return u.n }

// The struct implements an interface of the package.
type sizer interface{ size() int }

type self map[string]self

type sized struct {
	s self
	n int
}

func (s sized) size() int { return s.n }

//lean:ensures true
func Size(s sized) int { return s.n }

// The struct has the type as an embedded field.
type embeds struct {
	self
	n int
}

//lean:ensures true
func Embeds(e embeds) int { return e.n }
