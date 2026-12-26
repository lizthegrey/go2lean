// Package nilparamreject has assignments to a pointer parameter that the
// function writes, which are errors.
package nilparamreject

type T struct {
	n int
	a [4]int
	q *T
	s []int
}

// Other sets p to another pointer.
func Other(p *T) {
	p.n = 1
	p = &T{}
}

// Target names p in another target: Go writes the old memory.
func Target(p *T) {
	p.n = 1
	p, p.n = nil, 2
}

// Alias has another name for a part of the memory.
func Alias(p *T) int {
	e := &p.a[1]
	*e = 1
	p = nil
	*e = 2
	return *e
}

// Slice is the same for a slice.
func Slice(p *T) int {
	s := p.a[:]
	s[0] = 1
	p = nil
	s[0] = 2
	return s[0]
}

// Second has a second pointer.
func Second(p *T) int {
	q := p
	p.n = 1
	p = nil
	q.n = 2
	return q.n
}

// Nil sets a slice, and not a pointer.
func Nil(s []int) {
	s[0] = 1
	s = nil
}

// Lit sets p in a function literal.
func Lit(p *T) {
	p.n = 1
	f := func() { p = nil }
	f()
	p.n = 2
}

// Defer reads p at the defer.
func Defer(p *T) {
	defer see(p)
	p.n = 1
	p = nil
}

func see(p *T) int { return p.n }

func set(p **T) { *p = nil }

// Addr sets p through its address.
func Addr(p *T) {
	p.n = 1
	set(&p)
}

// Items writes a part of *p through a copy: the caller sees the write.
func Items(p *T) {
	p.n = 1
	s := p.s
	p = nil
	s[0] = 1
}
