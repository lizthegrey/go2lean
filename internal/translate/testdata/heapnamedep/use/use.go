// Package use has trusted functions that give a node to another package (issue #1095).
package use

import "example.com/heapnamedep/lib"

//lean:heap
type P struct{ n int }

type H struct{ q *int }

type W struct{ p *P }

func (w W) Get() *int { return &w.p.n }

//lean:trusted
//lean:ensures true
func t1(p *P) *int { return lib.First(p).(*int) }

//lean:trusted
//lean:ensures true
func t2(p *P) H { var i lib.I = W{p}; return H{lib.Call(i)} }

//lean:trusted
//lean:ensures true
func t3(p *P) H { return H{lib.J{X: W{p}}.Get()} }

//lean:trusted
//lean:ensures true
func t4(p *P) H { f := lib.Call; return H{f(W{p})} }

//lean:trusted
//lean:ensures true
func t5(p *P) H { return H{lib.J.Get(lib.J{X: W{p}})} }

//lean:trusted
//lean:ensures true
func t6(p *P) H { var i lib.I = lib.J{X: W{p}}; return H{i.Get()} }

//lean:trusted
//lean:ensures true
func t7(p *P) H { var b lib.Box[*int]; b.Put(&p.n); return H{b.Take()} }
