// Package omittedpointer has structs with a field that has no model, where a pointer to the struct
// implements an interface of the package and the struct does not (issue #1566). The interface holds
// no pointer in the model, so the struct keeps its other fields.
package omittedpointer

type Named interface{ Name() string }

// Any is an interface with no methods, which each type implements.
type Any interface{}

type Route struct {
	name  string
	skip  bool
	n     int
	limit int
	named map[string]*Route
	match []func(r *Route) bool
}

func New(name string, n int) *Route { return &Route{name: name, n: n} }

func (r *Route) Name() string { return r.name }

func (r *Route) SetSkip(b bool) *Route {
	r.skip = b
	return r
}

func (r *Route) Limit(n int) { r.limit = n + r.n }

func Use(name string, n int) (string, int, bool) {
	r := New(name, n)
	r.Limit(3)
	r.SetSkip(n > 2)
	return r.Name(), r.limit, r.skip
}

func Copy(n int) (int, int) {
	r := New("a", n)
	s := *r
	r.Limit(1)
	return r.limit, s.limit
}

func Nil(n int) string {
	var r *Route
	if n > 3 {
		r = New("b", n)
	}
	return r.Name()
}

// Plain is a struct that the interface can hold.
type Plain struct{ s string }

func (p Plain) Name() string { return p.s }

func Through(s string) string {
	var n Named = Plain{s}
	return n.Name()
}
