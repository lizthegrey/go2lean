// Package keep has a trusted function that gives a node to a package with a variable for
// it (issue #1095).
package keep

import "example.com/heapnamedep/keeper"

//lean:heap
type P struct{ N int }

type W struct{ P *P }

//lean:trusted
//lean:ensures true
func t1(p *P) { keeper.Keep(W{p}) }
