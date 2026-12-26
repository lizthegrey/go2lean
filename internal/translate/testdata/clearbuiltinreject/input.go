// Package clearbuiltinreject has the uses of clear that go2lean rejects.
package clearbuiltinreject

var pool [8]byte

// Pool writes a package-level array.
func Pool() { clear(pool[:]) }

// Map clears a map.
func Map(m map[string]int) { clear(m) }

// Keep clears a slice that has a second name.
func Keep(s []int) []int {
	y := s
	clear(s)
	return y
}

// S has a slice.
type S struct{ xs []int }

// Val writes the slice of a struct value: the caller sees it in Go.
func Val(s S) { clear(s.xs) }

// Alias clears an array that another pointer reaches, and gives that pointer.
func Alias(p *[8]byte) (*[8]byte, byte) {
	q := p
	r := q
	clear(p[:])
	return r, q[0]
}
