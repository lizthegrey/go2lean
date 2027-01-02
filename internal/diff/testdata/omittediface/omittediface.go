// Package omittediface has structs with an interface of the package in a field, where code that is
// left out of the model gives the interface a value with no case (issues #1566 and #1768). The
// model leaves out the field, so the struct does not need the interface.
package omittediface

type matcher interface{ Match(n int) bool }

type rx struct{ n int }

func (r *rx) Match(n int) bool { return r != nil && n > r.n }

func (r *Route) addMatcher(m matcher) { r.list = append(r.list, m) }

func (r *Route) Regexp(n int) { r.addMatcher(&rx{n}) }

type conf struct {
	m    matcher
	skip bool
}

type Route struct {
	name  string
	one   matcher
	ptr   *matcher
	list  []matcher
	array [2]matcher
	byKey map[string]matcher
	keys  map[matcher]int
	deep  []map[int][]matcher
	c     conf
	cs    []*conf
	named map[string]*Route
}

//lean:requires r != nil
//lean:ensures result == r.name
func (r *Route) GetName() string { return r.name }

//lean:requires r != nil
//lean:ensures result == r.c.skip
func (r *Route) Skip() bool { return r.c.skip }

//lean:requires r != nil
//lean:ensures r.name == name
func (r *Route) SetName(name string) *Route {
	r.name = name
	return r
}

//lean:ensures result.name == name
func New(name string) *Route { return &Route{name: name} }

// BadSkip has a false contract.
//
//lean:requires r != nil
//lean:ensures result == (r.name == "")
func BadSkip(r *Route) bool { return r.c.skip }
