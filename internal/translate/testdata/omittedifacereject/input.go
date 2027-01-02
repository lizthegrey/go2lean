// Package omittedifacereject has the uses of an interface to which code that is left out of the
// model gives a value with no case, and of a field with the interface (issues #1566 and #1768).
package omittedifacereject

type matcher interface{ Match(n int) bool }

type rx struct{ n int }

func (r *rx) Match(n int) bool { return n > r.n }

func use(m matcher) { _ = m }

func Bad(r *rx) { use(r) }

type Route struct {
	name string
	list []matcher
}

//lean:may_panic
func Len(r *Route) int { return len(r.list) }

//lean:may_panic
func First(r *Route, n int) bool { return r.list[0].Match(n) }

//lean:may_panic
func Param(r *Route, m matcher) string { return r.name }

//lean:may_panic
func Literal() Route { return Route{name: "a", list: nil} }

//lean:may_panic
func Result() []matcher { return nil }

//lean:may_panic
func Any(r Route) any { return r }

// The model refuses a struct that only names the type of the list.

type matchers []matcher

type Group struct {
	name string
	list matchers
}

//lean:may_panic
func GroupName(g *Group) string { return g.name }
