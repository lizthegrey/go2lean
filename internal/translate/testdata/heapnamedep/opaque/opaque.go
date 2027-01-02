// Package opaque has trusted functions that give a node, in a value of another type, to
// another package. No method here takes the address of a place in the node (issue #1095).
package opaque

import (
	"context"

	"example.com/heapnamedep/lib"
)

//lean:heap
type P struct{ N int }

type H struct{ q *int }

type W struct{ P *P }

//lean:trusted
//lean:ensures true
func t1(p *P) H { return H{lib.First(p).(*int)} }

//lean:trusted
//lean:ensures true
func t2(p *P) H { var i any = p; return H{lib.First(i).(*int)} }

//lean:trusted
//lean:ensures true
func t3(p *P) H { f := lib.First; return H{f(p).(*int)} }

//lean:trusted
//lean:ensures true
func t4(p *P) H { return H{lib.First(&W{p}).(*int)} }

//lean:trusted
//lean:ensures true
func t5(p *P) H { return H{lib.First(func() *P { return p }).(*int)} }

//lean:trusted
//lean:ensures true
func t6(p *P) H { b := lib.Box[*P]{}; b.Put(p); return H{&b.Take().N} }

//lean:trusted
//lean:ensures true
func t7(i any) H { return H{lib.First(i).(*int)} }

type G interface{ First() any }

//lean:trusted
//lean:ensures true
func t8(p *P) H { var g G = lib.K{X: p}; return H{g.First().(*int)} }

//lean:trusted
//lean:ensures true
func t9(g G) H { return H{g.First().(*int)} }

//lean:trusted
//lean:ensures true
func t10(p *P) H { return H{lib.FromContext(context.WithValue(context.Background(), 1, p)).(*int)} }

type E struct{ P *P }

func (E) Error() string { return "" }

//lean:trusted
//lean:ensures true
func t11(p *P) H { var err error = E{p}; return H{lib.First(err).(*int)} }
