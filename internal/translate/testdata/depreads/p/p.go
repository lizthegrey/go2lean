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

//lean:requires 0 < len(src)
//lean:ensures src[0] == old(src)[0]
func CallsWrap(src []byte) { q.Wrap(src) }

//lean:trusted
//lean:requires 0 < len(src)
func wrap(src []byte) { q.Next(src, -1) }

//lean:requires 0 < len(src)
//lean:ensures src[0] == old(src)[0]
func CallsNext(src []byte) { wrap(src) }

// AnyWrap reaches Next through a trusted function of this package, so its contract
// excludes the same calls as the one of Any.
//
//lean:may_panic
//lean:requires 0 < len(src)
//lean:ensures 0 < len(src)
func AnyWrap(src []byte) { wrap(src) }
