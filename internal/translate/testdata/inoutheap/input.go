// Package inoutheap has calls that write an argument, in expressions of functions that use the
// heap or a package-level variable that changes (issue #1566).
package inoutheap

//lean:heap
type Route struct {
	N    int8
	Next *Route
}

type Router struct {
	routes []*Route
	n      int8
}

var total int

func (r *Router) newRoute() *Route {
	route := &Route{N: r.n}
	r.routes = append(r.routes, route)
	return route
}

//lean:may_panic
func (t *Route) set(n int8) *Route { t.N = n; total += 10; return t }

func (r *Router) tick() int8 { r.n++; total++; return r.n }

//lean:may_panic
func (r *Router) inc(n *Route) int8 { r.n++; n.N++; return n.N }

// Chain calls a method of the new node.
//
//lean:may_panic
func Chain(a, b int8) (int8, int8, int) {
	total = 0
	r := &Router{n: a}
	t := r.newRoute().set(b).set(b + 1)
	v := r.newRoute().N + 1
	return v, t.N, len(r.routes) + total
}

// If reads the state after the call.
//
//lean:may_panic
func If(n *Route, a int8) int {
	total = 0
	r := &Router{n: a}
	if a > 100 {
		return 1
	} else if r.inc(n) > 2 && n.N > 4 {
		return total
	}
	if r.tick() > 3 && a > 1 {
		total = 7
	}
	return total + int(r.n)
}

// Other writes the same node under two names.
//
//lean:may_panic
func Other(n, m *Route, a int8) (int8, int8) {
	r := &Router{n: a}
	v := r.inc(n) + 1
	var w = r.inc(m) * 2
	m.N = r.inc(n) + 1
	switch r.tick() + 1 {
	case 3:
		return v, m.N
	}
	return w, r.tick()
}
