// Package hide has functions that give the memory of a parameter back in ways
// that the shared pairs do not follow (issue #1265).
package hide

import "unsafe"

func Same(p *byte) *byte { return p }

func Unsafe(p *byte) *byte { return (*byte)(unsafe.Pointer(p)) }

func Channel(p *byte) *byte {
	ch := make(chan *byte, 1)
	ch <- p
	return <-ch
}

func Closure(p *byte) (r *byte) {
	func() { r = p }()
	return r
}

//lean:trusted
func Trusted(p *byte) *byte { return Channel(p) }

// Slot keeps a pointer in a channel.
type Slot struct{ p *byte }

func NewSlot(p *byte) Slot { return Slot{p} }

func (s Slot) Get() *byte { return Channel(s.p) }

// Copy gives new memory.
func Copy(p *byte) *byte {
	x := *p
	return &x
}
