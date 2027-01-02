// Package heapnamelen has methods that only the library calls, and that give a slice
// of a node a second name (issue #1095).
package heapnamelen

import (
	"sort"
)

type K struct{ d []int }

//lean:heap
type P struct {
	n    int
	xs   []int
	a    [4]int
	next *P
}

type K2 struct {
	n    int
	xs   []int
	a    [4]int
	next *P
}

func first(xs []int) (p P) { p.xs = xs; return p }

var gl []int

type byX []int

func (b byX) Len() int { gl = b; return 0 }

func (b byX) Less(i, j int) bool { return b[i] < b[j] }

func (b byX) Swap(i, j int) {}

type wranged struct {
	p *P
	k *K
}

func (w wranged) Len() int {
	w.k.d = []int{1}
	for _, w.p.xs = range [][]int{w.k.d} {
	}
	return 0
}

func (w wranged) Less(i, j int) bool { return false }

func (w wranged) Swap(i, j int) {}

//lean:trusted
//lean:requires p != nil && k != nil
//lean:ensures k != nil && len(k.d) == 1 && k.d[0] == 1 && len(p.xs) == 1
func ranged(p *P, k *K) { sort.Sort(wranged{p, k}) }

type wrangedNode struct {
	p *P
	k *K
}

func (w wrangedNode) Len() int {
	w.k.d = []int{1}
	for _, *w.p = range []P{first(w.k.d)} {
	}
	return 0
}

func (w wrangedNode) Less(i, j int) bool { return false }

func (w wrangedNode) Swap(i, j int) {}

//lean:trusted
//lean:requires p != nil && k != nil
//lean:ensures k != nil && len(k.d) == 1 && k.d[0] == 1 && len(p.xs) == 1
func rangedNode(p *P, k *K) { sort.Sort(wrangedNode{p, k}) }

type wvariable struct {
	p *P
	k *K
}

func (w wvariable) Len() int { w.k.d = []int{1}; var v P; v.xs = w.k.d; *w.p = v; return 0 }

func (w wvariable) Less(i, j int) bool { return false }

func (w wvariable) Swap(i, j int) {}

//lean:trusted
//lean:requires p != nil && k != nil
//lean:ensures k != nil && len(k.d) == 1 && k.d[0] == 1 && len(p.xs) == 1
func variable(p *P, k *K) { sort.Sort(wvariable{p, k}) }

type wcalled struct {
	p *P
	k *K
}

func (w wcalled) Len() int { w.k.d = []int{1}; *w.p = first(w.k.d); return 0 }

func (w wcalled) Less(i, j int) bool { return false }

func (w wcalled) Swap(i, j int) {}

//lean:trusted
//lean:requires p != nil && k != nil
//lean:ensures k != nil && len(k.d) == 1 && k.d[0] == 1 && len(p.xs) == 1
func called(p *P, k *K) { sort.Sort(wcalled{p, k}) }

type wsame struct {
	p *P
	k *K
}

func (w wsame) Len() int { w.k.d = []int{1}; var v K2; v.xs = w.k.d; *w.p = P(v); return 0 }

func (w wsame) Less(i, j int) bool { return false }

func (w wsame) Swap(i, j int) {}

//lean:trusted
//lean:requires p != nil && k != nil
//lean:ensures k != nil && len(k.d) == 1 && k.d[0] == 1 && len(p.xs) == 1
func same(p *P, k *K) { sort.Sort(wsame{p, k}) }

type welided struct {
	p *P
	k *K
}

func (w welided) Len() int { w.k.d = []int{1}; w.p.next = []*P{{xs: w.k.d}}[0]; return 0 }

func (w welided) Less(i, j int) bool { return false }

func (w welided) Swap(i, j int) {}

//lean:trusted
//lean:requires p != nil && k != nil
//lean:ensures k != nil && len(k.d) == 1 && k.d[0] == 1 && len(p.xs) == 1
func elided(p *P, k *K) { sort.Sort(welided{p, k}) }

type wsorted struct {
	p *P
	k *K
}

func (w wsorted) Len() int { w.k.d = []int{1}; sort.Sort(byX(w.p.xs)); return 0 }

func (w wsorted) Less(i, j int) bool { return false }

func (w wsorted) Swap(i, j int) {}

//lean:trusted
//lean:requires p != nil && k != nil
//lean:ensures k != nil && len(k.d) == 1 && k.d[0] == 1 && len(p.xs) == 1
func sorted(p *P, k *K) { sort.Sort(wsorted{p, k}) }

type wsortedArray struct {
	p *P
	k *K
}

func (w wsortedArray) Len() int { w.k.d = []int{1}; sort.Sort(byX(w.p.a[:])); return 0 }

func (w wsortedArray) Less(i, j int) bool { return false }

func (w wsortedArray) Swap(i, j int) {}

//lean:trusted
//lean:requires p != nil && k != nil
//lean:ensures k != nil && len(k.d) == 1 && k.d[0] == 1 && len(p.xs) == 1
func sortedArray(p *P, k *K) { sort.Sort(wsortedArray{p, k}) }

//lean:trusted
//lean:ensures true
func direct(p *P) int { sort.Sort(byX(p.a[:])); return gl[0] }

type wembedded struct {
	p *P
	k *K
}

func (w wembedded) Len() int {
	w.k.d = []int{1}
	x := struct{ *P }{w.p}
	for _, x.xs = range [][]int{w.k.d} {
	}
	return 0
}

func (w wembedded) Less(i, j int) bool { return false }

func (w wembedded) Swap(i, j int) {}

//lean:trusted
//lean:ensures true
func embedded(p *P, k *K) { sort.Sort(wembedded{p, k}) }

type wrangedKey struct {
	p *P
	k *K
}

func (w wrangedKey) Len() int {
	w.k.d = []int{1}
	for *w.p = range func(y func(P) bool) { y(P{}) } {
	}
	return 0
}

func (w wrangedKey) Less(i, j int) bool { return false }

func (w wrangedKey) Swap(i, j int) {}

//lean:trusted
//lean:ensures true
func rangedKey(p *P, k *K) { sort.Sort(wrangedKey{p, k}) }

//lean:trusted
//lean:ensures true
func asserted(p *P) int { x := any(byX(p.a[:])); sort.Sort(x.(sort.Interface)); return gl[0] }

type wkey struct {
	p *P
	k *K
}

func (w wkey) Len() int {
	x := struct{ *P }{w.p}
	for x.xs = range func(y func([]int) bool) { y(w.k.d) } {
	}
	return 0
}

func (w wkey) Less(i, j int) bool { return false }

func (w wkey) Swap(i, j int) {}

//lean:trusted
//lean:ensures true
func key(p *P, k *K) { sort.Sort(wkey{p, k}) }

type wtuple struct {
	p *P
	k *K
}

func two(k *K) (int, []int) { return 1, k.d }

func (w wtuple) Len() int { x := struct{ *P }{w.p}; x.n, x.xs = two(w.k); return 0 }

func (w wtuple) Less(i, j int) bool { return false }

func (w wtuple) Swap(i, j int) {}

//lean:trusted
//lean:ensures true
func tuple(p *P, k *K) { sort.Sort(wtuple{p, k}) }
