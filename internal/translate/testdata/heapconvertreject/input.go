// Package heapconvertreject has code that go2lean leaves out and that gives a //lean:heap
// node a second name of another type (issue #1730).
package heapconvertreject

//lean:heap
type a struct{ n int }

//lean:heap
type b struct{ n int }

// f is true in the model for each p and q: they are in two stores.
//
//lean:requires p != nil && q != nil
//lean:ensures r == 1
func f(p *a, q *b) (r int) {
	p.n = 1
	q.n = 2
	return p.n
}

func F() int {
	p := &a{}
	return f(p, (*b)(p))
}

//lean:heap
type c struct{ s, t string }

//lean:heap
type c2 struct{ s, t string }

type plain struct{ s, t string }

//lean:requires p != nil && q != nil
//lean:ensures r == "a"
func g(p *c, q *c2) (r string) {
	p.s = "a"
	q.s = "b"
	return p.s
}

// Two steps, through a type that is not marked.
func G() string {
	p := &c{}
	q := (*plain)(p)
	return g(p, (*c2)(q))
}

//lean:heap
type e struct{ x string }

//lean:heap
type e2 struct{ x string }

//lean:requires p != nil && q != nil
//lean:ensures r == "a"
func i(p *e, q *e2) (r string) {
	p.x = "a"
	q.x = "b"
	return p.x
}

func toE2[P interface{ *e }](p P) *e2 { return (*e2)(p) }

func I() string {
	p := &e{}
	return i(p, toE2(p))
}

//lean:heap
type v struct{ x bool }

//lean:heap
type v2 struct{ x bool }

var one = &v{}

// A function literal of a variable.
var two = func() *v2 { return (*v2)(one) }

//lean:requires p != nil && q != nil
//lean:ensures r
func j(p *v, q *v2) (r bool) {
	p.x = true
	q.x = false
	return p.x
}

func J() bool { return j(one, two()) }

// A pointer to a part of a node: a field, or an element in it.
type part struct{ x, y uint8 }

//lean:heap
type owner struct {
	in part
	k  int
}

//lean:heap
type whole struct{ x, y uint8 }

//lean:requires p != nil && q != nil
//lean:ensures r == 1
func setPart(p *owner, q *whole) (r uint8) {
	p.in.x = 1
	q.x = 2
	return p.in.x
}

func Part() uint8 {
	p := &owner{}
	return setPart(p, (*whole)(&p.in))
}

type item struct{ u, v uint16 }

//lean:heap
type items struct{ list []item }

//lean:heap
type front struct{ u, v uint16 }

//lean:requires q != nil && p != nil
func (q *front) Sum(p *items) int { return len(p.list) + int(q.u) }

func Elem() *front {
	p := &items{list: []item{{1, 2}}}
	return (*front)(&p.list[0])
}

// The place is a package-level variable.
type config struct{ level uint32 }

var current config

//lean:heap
type setting struct{ level uint32 }

//lean:requires s != nil
func (s *setting) Get() uint32 { return s.level }

func Var() *setting { return (*setting)(&current) }

//lean:heap
type m1 struct{ t int8 }

//lean:heap
type m2 struct{ t int8 }

//lean:heap
type m3 struct{ t int8 }

// toEither has two marked types, and setBoth uses only the second one.
func toEither[P interface{ *m2 | *m3 }](p *m1) P { return P(p) }

//lean:requires p != nil && q != nil
//lean:ensures r == 1
func setBoth(p *m1, q *m3) (r int8) {
	p.t = 1
	q.t = 2
	return p.t
}

func K() int8 {
	p := &m1{}
	return setBoth(p, toEither[*m3](p))
}
