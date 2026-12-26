// Package heapnametrusted has trusted functions that use the address of a place in a node, and do not
// give it back (issue #1095).
package heapnametrusted

import (
	"encoding/json"
	"errors"
	"fmt"
	"reflect"
	"slices"
	"unsafe"
)

type C struct{ v int }

func (c *C) inc() int { c.v++; return c.v }

//lean:heap
type P struct {
	n int
	c C
	a [3]int
}

type box struct{ q *int }

//lean:trusted
//lean:ensures true
func ok1(p *P) *int { v := p.n; return &v }

//lean:trusted
//lean:ensures true
func ok2(p *P) []int { return append([]int(nil), p.a[:]...) }

//lean:trusted
//lean:ensures true
func ok3(p *P) *P { return p }

//lean:trusted
//lean:ensures true
func ok4(b []byte, p *P) error { return json.Unmarshal(b, &p.n) }

//lean:trusted
//lean:ensures true
func ok5(s string, p *P) (int, error) { return fmt.Sscan(s, &p.n) }

//lean:trusted
//lean:ensures true
func ok6(p *P) int { return p.c.inc() }

//lean:trusted
//lean:ensures true
func ok7(p *P) error { p.c.inc(); return errors.New("x") }

//lean:trusted
//lean:ensures true
func ok8(p *P, b *box) { x := &p.n; *x = 5 }

//lean:trusted
//lean:ensures true
func ok9(p *P) { reflect.ValueOf(&p.n).Elem().SetInt(5) }

//lean:trusted
//lean:ensures true
func ok10(p *P) { *(*int)(unsafe.Pointer(&p.n)) = 5 }

//lean:trusted
//lean:ensures true
func ok11(p *P) { m := map[string]*int{}; m["a"] = &p.n; *m["a"] = 5 }

//lean:trusted
//lean:ensures true
func ok12(p *P) { x := any(&p.n); *(x.(*int)) = 5 }

//lean:heap
type N struct {
	n  int
	xs []int
	r  *N
}

//lean:trusted
//lean:ensures true
func ok14(p *N) *N {
	c := &N{n: (*p).n, r: p.r}
	for _, x := range p.xs {
		c.xs = append(c.xs, x)
	}
	return c
}

//lean:trusted
//lean:ensures true
func ok15(p, q *N) { *p = N{n: q.n} }

//lean:trusted
//lean:ensures true
func ok17(xs []int) []int { return slices.Collect(slices.Values(xs)) }

func deref[T any](x *T) T { return *x }

//lean:trusted
//lean:ensures true
func ok18(x *int) []int { return []int{deref(x)} }

//lean:trusted
//lean:ensures true
func ok19(p *P) int { v := *p; return v.n }
