// Package arraypointerreject has writes to an array that a second pointer
// reaches, which the model would not show.
package arraypointerreject

// Two writes through one of two parameters.
func Two(p, q *[4]int) int {
	p[0] = 1
	return q[0]
}

// Same gives one array for both.
func Same() int {
	var a [4]int
	return Two(&a, &a)
}

var pool [4]int

// Pool gives a package-level array.
func Pool() { Set(&pool) }

// Set writes an element.
func Set(p *[4]int) { p[0] = 1 }

// Kept keeps the array in the result, and writes it after.
func Kept(p *[4]int) (*[4]int, int) {
	q := p
	r := q
	p[1] = 2
	return r, q[1]
}

// S has a pointer to an array.
type S struct{ p *[4]int }

// Val writes the array of a struct value: the caller sees it in Go.
func Val(s S) { s.p[0] = 1 }

// Copy writes through one of two structs with one array.
func Copy(s *S) int {
	c := *s
	c.p[0] = 1
	return s.p[0]
}

// Swap reads two elements through two names.
func Swap(a, b *[2]int) {
	a[0], b[0] = b[0], a[0]
}

// Same2 gives one array for both.
func Same2(x *[2]int) { Swap(x, x) }

// Elem gives the address of an element to a function that writes it.
func Elem(p *[4]int) { set(&p[2]) }

func set(x *int) { *x = 7 }
