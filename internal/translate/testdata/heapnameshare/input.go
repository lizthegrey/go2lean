// Package heapnameshare has trusted functions that give a slice of a node a second name in a
// method that only the library calls (issue #1095).
package heapnameshare

import "fmt"

//lean:heap
type N struct {
	n    int
	xs   []int
	next *N
}

type H struct{ q []int }

type wstore struct {
	p  *N
	ys []int
}

func (x wstore) Write(b []byte) (int, error) { x.p.xs = x.ys; return len(b), nil }

//lean:trusted
//lean:ensures true
func store(p *N, ys []int) { fmt.Fprint(wstore{p, ys}, 1) }

type waddress struct {
	p  *N
	ys []int
}

func (x waddress) Write(b []byte) (int, error) { q := &x.p.xs; *q = x.ys; return len(b), nil }

//lean:trusted
//lean:ensures true
func address(p *N, ys []int) { fmt.Fprint(waddress{p, ys}, 1) }

type wliteral struct {
	p  *N
	ys []int
}

func (x wliteral) Write(b []byte) (int, error) { x.p.next = &N{xs: x.ys}; return len(b), nil }

//lean:trusted
//lean:ensures true
func literal(p *N, ys []int) { fmt.Fprint(wliteral{p, ys}, 1) }

type wwhole struct{ p, q *N }

func (x wwhole) Write(b []byte) (int, error) { *x.q = N{xs: x.p.xs}; return len(b), nil }

//lean:trusted
//lean:ensures true
func whole(p, q *N) { fmt.Fprint(wwhole{p, q}, 1) }

type wread struct {
	p *N
	h *H
}

func (x wread) Write(b []byte) (int, error) { x.h.q = x.p.xs; return len(b), nil }

//lean:trusted
//lean:ensures true
func read(p *N) (h H) { fmt.Fprint(wread{p, &h}, 1); return h }

func set(a *[]int, v []int) { *a = v }

type wcall struct {
	p  *N
	ys []int
}

func (x wcall) Write(b []byte) (int, error) { set(&x.p.xs, x.ys); return len(b), nil }

//lean:trusted
//lean:ensures true
func call(p *N, ys []int) { fmt.Fprint(wcall{p, ys}, 1) }
