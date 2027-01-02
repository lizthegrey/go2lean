// Package heapnamelostlib has trusted functions that give back the address of a place in
// a node that a method gets or takes when the library calls the method (issue #1095).
package heapnamelostlib

import (
	"container/heap"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"sort"
)

//lean:heap
type P struct{ n int }

type H struct{ q *int }

// w has methods that only the library calls.
type w struct {
	p *P
	h *H
}

func (x w) Len() int { x.h.q = &x.p.n; return 0 }

func (x w) Less(i, j int) bool { return false }

func (x w) Swap(i, j int) {}

//lean:trusted
//lean:ensures true
func bySort(p *P) (h H) { sort.Sort(w{p, &h}); return h }

type wr struct {
	p *P
	h *H
}

func (x wr) Write(b []byte) (int, error) { x.h.q = &x.p.n; return len(b), nil }

func (x wr) Read(b []byte) (int, error) { x.h.q = &x.p.n; return 0, io.EOF }

//lean:trusted
//lean:ensures true
func byFprint(p *P) (h H) { fmt.Fprint(wr{p, &h}, 1); return h }

//lean:trusted
//lean:ensures true
func byRead(p *P) (h H) { io.ReadAll(wr{p, &h}); return h }

type er struct {
	p *P
	h *H
}

func (x er) Error() string { return "" }

func (x er) As(any) bool { x.h.q = &x.p.n; return false }

//lean:trusted
//lean:ensures true
func byAs(p *P) (h H) { var t *json.SyntaxError; errors.As(er{p, &h}, &t); return h }

type hp struct{ w }

func (x hp) Push(any) {}

func (x hp) Pop() any { x.h.q = &x.p.n; return nil }

//lean:trusted
//lean:ensures true
func byPop(p *P) (h H) { heap.Pop(hp{w{p, &h}}); return h }

type mj struct {
	p *P
	h *H
}

func (x mj) MarshalJSON() ([]byte, error) { x.h.q = &x.p.n; return []byte("1"), nil }

//lean:trusted
//lean:ensures true
func byJSON(p *P) (h H) { json.Marshal(mj{p, &h}); return h }
