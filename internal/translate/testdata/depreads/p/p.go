// Package p reaches the assembly of package q. A call that breaks the requires lines of
// q.Next can write src.
package p

import "example.com/depreads/q"

// Any can panic, so its contract excludes such a call (GoError.mayPanic).
//
//lean:may_panic
//lean:requires 0 < len(src)
//lean:ensures src[0] == old(src)[0]
func Any(src []byte) int { return q.Helper(src, -1) }

//lean:trusted
//lean:requires 0 < len(src)
func wrap(src []byte) { q.Helper(src, -1) }

//lean:requires 0 < len(src)
//lean:ensures src[0] == old(src)[0]
func CallsNext(src []byte) { wrap(src) }

//lean:trusted
func call(f func(src []byte, i int) int) { f(make([]byte, 1), -1) }

//lean:ensures true
func Value() { call(q.Next) }

func step(src []byte, i int) int { return q.Helper(src, i) }

//lean:ensures true
func ValueStep() { call(step) }
