// Package pauseget gives the flags a function of package pausefunc (issue #1640).
package pauseget

import (
	"flag"

	"example.com/fmtcross/pausefunc"
)

func init() { flag.Func("x", "", pausefunc.Get()) }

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
