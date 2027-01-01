// Package pauseindirect logs to the writer of package lockwriter, which only the body of
// package lockinit names (issues #1422 and #1640).
package pauseindirect

import (
	"log"

	_ "example.com/fmtcross/lockinit"
)

// G is shared.
type G struct{ N int }

//lean:may_panic
//lean:requires g != nil
//lean:ensures r
func Same(g *G) (r bool) {
	x := g.N
	log.Print("a")
	return x == g.N
}
