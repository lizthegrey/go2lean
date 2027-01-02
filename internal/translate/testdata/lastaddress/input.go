// Package lastaddress takes the address of a variable that nothing uses again (#1566).
package lastaddress

type Level int

type Opts struct {
	level *Level
	set   bool
}

// SetLevel stores the address of a parameter.
func (o *Opts) SetLevel(l Level) { o.level = &l }

type Version struct {
	major int
	pre   []int
}

func parse(n int) (Version, bool) { return Version{major: n, pre: []int{n}}, n > 0 }

// New names the pointer. The memory in v moves to it.
func New(n int) (*Version, bool) {
	v, ok := parse(n)
	vp := &v
	return vp, ok
}

type Stamp struct{ at *int }

// NewStamp has the address in a literal.
func NewStamp(at int) *Stamp { return &Stamp{at: &at} }

// Fill writes the variable first.
func (s *Stamp) Fill(at int) {
	if s.at == nil {
		at++
		s.at = &at
	}
}

// Each makes a variable for each element.
func Each(xs []int) int {
	n := 0
	for _, x := range xs {
		y := x + 1
		p := &y
		*p += 2
		n += *p
	}
	return n
}

type Row struct {
	n int
	s []int
}

// The names below only read and write the place, and need no new memory: what the
// variable holds has another name.

func Name(rs []Row) int {
	if len(rs) == 0 {
		return 0
	}
	r := rs[0]
	p := &r
	p.n++
	return p.n + len(p.s)
}

func Elems(s []int) []int { p := &s; return *p }

func Size(m map[string]int) int { p := &m; return len(*p) }

func Two(q *int, x int) {
	if q != nil {
		p := &q
		**p = x
	}
}

// Same gives the pointer the name of the variable.
func Same(x int) *int {
	if x > 0 {
		x := &x
		return x
	}
	return nil
}
