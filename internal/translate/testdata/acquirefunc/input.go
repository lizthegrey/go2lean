// Package acquirefunc registers a function value that go2lean does not follow, and a function
// literal of the package acquires a mutex (issue #1640).
package acquirefunc

import (
	"flag"
	"sync"
)

var mu sync.Mutex

func get() []func(string) error {
	return []func(string) error{func(string) error { mu.Unlock(); mu.Lock(); return nil }}
}

func init() { flag.Func("x", "", get()[0]) }

// G is shared.
type G struct{ N int }

//lean:may_panic
//lean:requires g != nil
//lean:ensures r
func Same(g *G) (r bool) {
	x := g.N
	flag.Parse()
	return x == g.N
}
