// Package q has a function in assembly that only reads src (//lean:reads).
package q

// Next writes src if i is negative, which its contract does not permit.
//
//lean:trusted
//lean:reads src
//lean:requires 0 <= i && i <= len(src)
//go:noescape
func Next(src []byte, i int) (n int)

// Helper reaches Next.
func Helper(src []byte, i int) int { return Next(src, i) }

//lean:trusted
//lean:requires 0 < len(src)
func Wrap(src []byte) { Next(src, -1) }
