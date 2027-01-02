// Package outsidestateerr calls methods of values that a caller gives where the model cannot take
// the state as unknown after the call (issue #1161).
package outsidestateerr

import "io"

//lean:heap
type node struct{ n int }

var count int

var buf [4]byte

func Clear() { count = 0; buf = [4]byte{} }

func Literal(e error) string {
	count = 1
	f := func() string { return e.Error() }
	return f()
}

func Defer(e error) { count = 1; defer text(e) }

func text(e error) string { return e.Error() }

func State(r io.Reader) { io.ReadFull(r, buf[:]) }

func Order(e error) int { count = 1; return count + len(e.Error()) }

func HeapOrder(p *node, e error) int { p.n = 1; return p.n + len(e.Error()) }
