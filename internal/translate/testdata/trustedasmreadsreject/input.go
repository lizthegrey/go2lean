// Package trustedasmreadsreject has uses of //lean:reads that go2lean does not
// take.
package trustedasmreadsreject

// keeps has no //go:noescape line.
//
//lean:trusted
//lean:reads src
func keeps(src []byte)

// panics can write src before a panic.
//
//lean:trusted
//lean:reads src
//lean:may_panic
//go:noescape
func panics(src []byte)

//lean:trusted
//lean:reads src
//lean:on_panic len(src) == 0
//go:noescape
func onPanic(src []byte)

// names names no parameter, and one that has no memory.
//
//lean:trusted
//lean:reads scr, n
//go:noescape
func names(src []byte, n int)

//lean:trusted
//lean:reads
//go:noescape
func empty(src []byte)

// types has parameters with pointers in their memory.
//
//lean:trusted
//lean:reads s, q
//go:noescape
func types(s []string, q *[]byte)

// body has a body, so go2lean reads there what it writes.
//
//lean:trusted
//lean:reads src
func body(src []byte) { src[0] = 1 }

//lean:reads src
//go:noescape
func untrusted(src []byte)
