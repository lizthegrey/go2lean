// Package acquireflag parses the flags with a function literal that acquires a mutex (issue
// #1640).
package acquireflag

import (
	"flag"
	"sync"
)

var mu sync.Mutex

func init() {
	flag.Func("x", "", func(string) error { mu.Unlock(); mu.Lock(); return nil })
}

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
