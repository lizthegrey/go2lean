// Package node has trusted functions that give a //lean:heap node to a package of another
// module, which can take the address of a place in it (issue #1095).
package node

import "github.com/acme/lib"

//lean:heap
type P struct{ N int }

type H struct{ q *int }

//lean:trusted
//lean:ensures true
func t1(p *P) H { return H{lib.Get(p).(*int)} }

// An error of another module can hold the address too.
//
//lean:trusted
//lean:ensures true
func t2(p *P) error { e, _ := lib.Get(p).(error); return e }

//lean:trusted
//lean:ensures true
func ok(p *P) int { return lib.Get(p).(int) }

type G interface{ Get() any }

//lean:trusted
//lean:ensures true
func t3(p *P) H { var g G = lib.Box{X: p}; return H{g.Get().(*int)} }
