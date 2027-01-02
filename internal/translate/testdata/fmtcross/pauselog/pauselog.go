// Package pauselog logs to the writer of package pausewriter, and parses its flag (issue
// #1640).
package pauselog

import (
	"flag"
	"log"

	_ "example.com/fmtcross/pausewriter"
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

//lean:may_panic
//lean:requires g != nil
//lean:ensures r
func Parse(g *G) (r bool) {
	x := g.N
	flag.Parse()
	return x == g.N
}
