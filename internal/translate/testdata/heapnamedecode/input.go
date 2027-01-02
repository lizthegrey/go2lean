// Package heapnamedecode has trusted functions that give the memory of a node to a method
// that the library calls with it (issue #1095).
package heapnamedecode

import (
	"encoding/binary"
	"encoding/json"
	"sort"
)

//lean:heap
type P struct {
	n  int
	b  [4]byte
	bb []byte
}

type K struct{ d []byte }

func (k *K) UnmarshalJSON(b []byte) error { k.d = b; return nil }

type X struct{ d []byte }

func (k *X) UnmarshalText(b []byte) error { k.d = b; return nil }

//lean:trusted
//lean:ensures true
func array(p *P, k *K) { json.Unmarshal(p.b[:], k) }

//lean:trusted
//lean:ensures true
func text(p *P, k *X) { json.Unmarshal(p.b[:], k) }

type order struct{ k *K }

func (o order) Uint16(b []byte) uint16 { o.k.d = b; return 0 }

func (o order) Uint32(b []byte) uint32 { return 0 }

func (o order) Uint64(b []byte) uint64 { return 0 }

func (o order) PutUint16(b []byte, v uint16) {}

func (o order) PutUint32(b []byte, v uint32) {}

func (o order) PutUint64(b []byte, v uint64) {}

func (o order) String() string { return "" }

//lean:trusted
//lean:ensures true
func dynamic(p *P, k *K) { var o binary.ByteOrder = order{k}; o.Uint16(p.b[:]) }

type wj struct {
	p *P
	k *K
}

func (w wj) Len() int { json.Unmarshal(w.p.bb, w.k); return 0 }

func (w wj) Less(i, j int) bool { return false }

func (w wj) Swap(i, j int) {}

//lean:trusted
//lean:ensures true
func inMethod(p *P, k *K) { sort.Sort(wj{p, k}) }

//lean:trusted
//lean:ensures true
func asAny(p *P, k *K) { var x any = k; json.Unmarshal(p.b[:], x) }
