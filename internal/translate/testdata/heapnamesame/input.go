// Package heapnamesame has trusted functions that give back the address of a place in a
// node, when the place has the same fields as a marked type (issue #1095).
package heapnamesame

import "encoding/json"

type C struct{ V, W int }

//lean:heap
type P2 struct{ V, W int }

//lean:heap
type P struct {
	n int
	C C
}

type H struct{ q *C }

func (c *C) UnmarshalJSON(b []byte) error { kept = append(kept, c); return nil }

var kept []*C

//lean:trusted
//lean:requires p != nil
//lean:ensures result != nil && result.V == old(p.C.V)
func T(p *P) *C { return &p.C }

//lean:ensures result == 1
func G() int { p := &P{C: C{1, 2}}; h := T(p); p.C.V = 40; return h.V }

//lean:trusted
//lean:ensures true
func inStruct(p *P) H { return H{&p.C} }

//lean:trusted
//lean:ensures true
func converted(p *P) *P2 { return (*P2)(&p.C) }

//lean:trusted
//lean:ensures true
func library(b []byte, p *P) int { json.Unmarshal(b, p); return len(kept) }

// Z has the fields of a marked type, and P3 is marked too.
type Z struct{ V, W int }

//lean:heap
type P3 struct{ V, W int }

type Keep struct{ z *Z }

//lean:trusted
//lean:ensures true
func toPlain(p *P2) *Z { return (*Z)(p) }

//lean:trusted
//lean:ensures true
func fromPlain(z *Z) *P2 { return (*P2)(z) }

//lean:trusted
//lean:ensures true
func toMarked(p *P2) *P3 { return (*P3)(p) }

//lean:trusted
//lean:ensures true
func keepPlain(p *P2, k *Keep) { k.z = (*Z)(p) }

//lean:trusted
//lean:ensures true
func writeMarked(p *P2) { (*P3)(p).V = 7 }

//lean:trusted
//lean:ensures true
func writePlain(z *Z) { (*P2)(z).V = 7 }
