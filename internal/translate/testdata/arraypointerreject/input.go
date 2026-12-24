// Package arraypointerreject has writes to an array that a second pointer
// reaches, which the model would not show.
package arraypointerreject

// Alias writes through one pointer and reads through a copy of it.
func Alias(p *[4]int) int {
	q := p
	p[0] = 1
	return q[0]
}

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
