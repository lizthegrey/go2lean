// Package pausegetnamed gives the flags a function of package pausenamed (issue #1640).
package pausegetnamed

import (
	"flag"

	"example.com/fmtcross/pausenamed"
)

func init() { flag.Func("x", "", pausenamed.Get()) }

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
