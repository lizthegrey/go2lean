// Package pastfield gives the address of a field to the functions of package deppast (issue
// #1674). The ones that read past the field can read the capacity of the slice next to it, so
// they are in GoIO. The functions with a name that starts with Ok do not.
package pastfield

import "example.com/fmtcross/deppast"

type R struct {
	n int
	s []int
}

//lean:trusted
func T(p *R) int { return deppast.Rd(&p.n) }

//lean:trusted
func TGet(p *R) int { return deppast.Get(&p.n, 24) }

//lean:trusted
func TDeep(p *R) int { return deppast.Deep(&p.n) }

//lean:trusted
func TSlice(p *R) int { return deppast.Slice(&p.n) }

//lean:trusted
func TSliceN(p *R) int { return deppast.SliceN(&p.n, 4) }

//lean:trusted
func TArr(p *R) int { return deppast.Arr(&p.n) }

//lean:trusted
func OkOwn(p *R) int { return deppast.Own(&p.n) }

//lean:trusted
func OkElem(b []byte) byte { return deppast.Byte(&b[0], 2) }

//lean:trusted
func OkLocal(n int) int { x := [4]int{n}; return deppast.Rd(&x[0]) }

//lean:trusted
func OkElemInt(b []int) int { return deppast.Rd(&b[0]) }

type M struct {
	s []int
	n int
}

//lean:trusted
func TTwo(p *R) int { return deppast.Two(&p.n) }

//lean:trusted
func TBefore(p *M) int { return deppast.Before(&p.n) }

//lean:trusted
func OkOne(p *R) int { return deppast.One(&p.n) }

//lean:trusted
func OkLow(p *R) byte { return deppast.Low(&p.n) }

//lean:trusted
func OkOther(p *R) int { x := make([]int, 4); return deppast.Other(&p.n, &x[0]) }

//lean:trusted
func TT(p *R) int { return deppast.RdT(&p.n) }

//lean:trusted
func TX(p *R) int { return deppast.RdX(deppast.X{P: &p.n}) }

//lean:trusted
func TPX(p *R) int { return deppast.RdPX(&deppast.X{P: &p.n}) }

//lean:trusted
func TVar(p *R) int { return deppast.RdVar(&p.n) }

//lean:trusted
func TRange(p *R) int { return deppast.RdRange([]*int{&p.n}) }

//lean:trusted
func TAny(p *R) int { return deppast.RdAny(&p.n) }

//lean:trusted
func TH(p *R) int { return deppast.RdH(&p.n) }

//lean:trusted
func TSet(p *R) int { return deppast.RdSet(&p.n) }

//lean:trusted
func TArray(p *R) int { return deppast.RdArr([1]*int{&p.n}) }

//lean:trusted
func TPP(p *R) int { return func() int { q := &p.n; return deppast.RdPP(&q) }() }

//lean:trusted
func TLit(p *R) int { return deppast.RdLit(&p.n) }

//lean:trusted
func OkSame(p *R) int { return deppast.SameT(&p.n) }

//lean:trusted
func OkText(p *R) int { return int(deppast.Text("ab", &p.n)) }

//lean:trusted
func OkSum(b []byte) byte { return deppast.Sum(b, 2) }

//lean:trusted
func OkPut(p *R) { deppast.Put(&p.n) }

//lean:trusted
func TAdd(p *R) { deppast.Add(&p.n) }

//lean:trusted
func TCore(p *R) int { return deppast.RdCore(&p.n) }

//lean:trusted
func OkNth(p *R) int { return deppast.Nth([]*int{&p.n}, 0) }

//lean:trusted
func OkHead(p *R) byte { return deppast.Head(deppast.Label{P: &p.n, S: "ab"}) }
