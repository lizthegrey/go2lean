// Package heapnamekept has trusted functions that use a node, or the address of a place
// in it, and give back or keep a value that can hold memory. None holds the address
// (issue #1095).
package heapnamekept

import (
	"encoding/json"
	"errors"
	"fmt"
	"maps"
	"reflect"
	"slices"
	"sort"
	"strings"
	"sync"
	"unsafe"
)

type C struct{ v int }

func (c *C) inc() int { c.v++; return c.v }

//lean:heap
type P struct {
	n    int
	c    C
	a    [3]int
	next *P
}

//lean:heap
type N struct {
	n  int
	xs []string
}

type box struct{ q *int }

//lean:trusted
//lean:ensures true
func recovers(p *P) (err error) {
	defer func() {
		if r := recover(); r != nil {
			err = errors.New("x")
		}
	}()
	p.n = 1
	return nil
}

//lean:trusted
//lean:ensures true
func equal(p, q *P) error {
	if reflect.DeepEqual(p, q) {
		return nil
	}
	return errors.New("x")
}

//lean:trusted
//lean:ensures true
func keys(p *P) []string {
	m := map[string]bool{}
	m[fmt.Sprint(p.n)] = true
	return slices.Sorted(maps.Keys(m))
}

//lean:trusted
//lean:ensures true
func size(p *P) []int { return []int{int(unsafe.Sizeof(*p))} }

//lean:trusted
//lean:ensures true
func decode(b []byte, p *P) (*int, error) { n := 1; return &n, json.Unmarshal(b, &p.n) }

//lean:trusted
//lean:ensures true
func scan(s string, p *P) (*int, error) {
	n := 1
	_, err := fmt.Sscan(s, &p.n, &p.a[1])
	return &n, err
}

//lean:trusted
//lean:ensures true
func local(p *P, b *box) { x := &p.n; *x = 5; y := &p.c; y.v = *x }

//lean:trusted
//lean:ensures true
func method(p *P, b *box) *int { v := p.c.inc(); return &v }

//lean:trusted
//lean:ensures true
func array(p *P) []int { return append([]int(nil), p.a[:]...) }

//lean:trusted
//lean:ensures true
func locked(p *P, mu *sync.Mutex) *int { mu.Lock(); defer mu.Unlock(); v := p.n; return &v }

//lean:trusted
//lean:ensures true
func list(p *P) (r []*P) {
	each(p, func(q *P) { r = append(r, q) })
	return r
}

func each(p *P, f func(*P)) {
	for range 3 {
		f(p)
		p = p.next
	}
}

//lean:trusted
//lean:ensures true
func text(p *N) []byte {
	var b strings.Builder
	for _, x := range p.xs {
		b.WriteString(x)
	}
	return []byte(b.String())
}

//lean:trusted
//lean:ensures true
func encode(p *N) ([]byte, error) { return json.Marshal(p) }

//lean:trusted
//lean:ensures true
func clone(p *P) []int { return slices.Clone(p.a[:]) }

//lean:trusted
//lean:ensures true
func sorted(p *P) []int { sort.Ints(p.a[:]); return []int{p.a[0]} }

//lean:trusted
//lean:ensures true
func ranged(p *P) []int {
	for _, x := range &p.a {
		return []int{x}
	}
	return nil
}

//lean:trusted
//lean:ensures true
func print(p *P) []byte { return []byte(fmt.Sprintf("%v %p", p, &p.n)) }

//lean:trusted
//lean:ensures true
func receiver(p *P) []int { x := &p.c; x.inc(); return []int{x.v} }

//lean:trusted
//lean:ensures true
func index(p *P) map[int]*P {
	m := map[int]*P{}
	for q := p; q != nil; q = q.next {
		m[q.n] = q
	}
	return m
}

//lean:trusted
//lean:ensures true
func sizeOfList(p *N) []int { return []int{int(unsafe.Sizeof(*p))} }

//lean:trusted
//lean:ensures true
func equalList(p, q *P) []int {
	if reflect.DeepEqual(p, q) {
		return []int{1}
	}
	return nil
}

//lean:trusted
//lean:ensures true
func decodeArray(p *P) *int { n := 1; json.Unmarshal([]byte("[1]"), &p.a); return &n }

//lean:trusted
//lean:ensures true
func same(p *P) *P { return &*p }
