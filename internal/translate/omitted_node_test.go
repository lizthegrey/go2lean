package translate

import (
	"strings"
	"testing"
)

// TestOmittedNode has code that go2lean leaves out of the model, in a package with a
// variable that reaches a //lean:heap node, and tells if it gives memory of a node a second
// name, so that bump can change b in F and the model would not see it (issue #1434).
func TestOmittedNode(t *testing.T) {
	for _, tc := range []struct {
		code string
		bad  bool
	}{
		{"func Set(b []byte) { top = &node{b: b} }", true},
		{"func Set(b []byte) { top = &node{}; top.b = b }", true},
		{"func Set(b []byte) { top = &node{b: b[:1]} }", true},
		{"func Set(b []byte) { top = &node{b: append(b, 1)} }", true},
		{"func Set(b []byte) { *top = node{b: b} }", true},
		{"func Set(b []byte) { x := []*node{{b: b}}; top = x[0] }", true},
		{"func Set(m map[int]int) { top = &node{m: m} }", true},
		{"func Set[T ~[]byte](b T) { top = &node{b: []byte(b)} }", true},
		{"var Set = func(b []byte) { top = &node{b: b} }", true},
		// The node can come from top, and go to it.
		{"func Put(p *node, b []byte) { p.b = b }", true},
		{"func New(b []byte) *node { return &node{b: b} }", true},
		{"func Get(p *node) []byte { return p.b }", true},
		{"func Local(p *node) []byte { x := p.b; return x }", true},
		{"func Addr(p *node) *int { return &p.n }", true},
		{"func Fill(ps ...*node) { x := make([]byte, 1); for _, p := range ps { p.b = x } }", true},
		{"func Fill(p, q *node) { x := make([]byte, 1); set := func(r *node) { r.b = x }; set(p); set(q) }", true},
		// go2lean does not look for the other uses of x.
		{"func Make(p *node) { x := make([]byte, 1); x[0] = 1; p.b = x }", true},
		{"func Part(p *node) { p.b = append(p.next.b[:0], 1) }", true},
		{"func Dup(p *node) node { return *p }", true},
		{"func Swap(p, q *node) { *p = *q }", true},
		// Another name for all of the node.
		{"type plain struct {\n\tb    []byte\n\tm    map[int]int\n\tn    int\n\tnext *node\n}\n\nfunc Set(u *plain) { top = (*node)(u) }", true},
		{"func Set(b []byte) { x := &node{}; reflect.ValueOf(x).Elem().Field(0).SetBytes(b); top = x }", true},
		{"func Set(b []byte) { x := &node{}; reflect.ValueOf(x).Elem().Field(0).Set(reflect.ValueOf(b)); top = x }", true},
		{"func Set(b []byte) { x := &node{}; v := reflect.Indirect(reflect.ValueOf(x)); v.Field(0).SetBytes(b); top = x }", true},
		{"var keep []byte\n\nfunc Make(p *node) { x := make([]byte, 1); p.b = x; keep = x }\n\n//lean:ensures true\nfunc Keep() { keep = nil }", true},
		{"func Make(p *node) []byte { x := make([]byte, 1); p.b = x; return x }", true},
		{"func Same(p, q *node) []byte { return append(p.b, q.b...) }", true},
		{"func Trim(p *node) []byte { return bytes.TrimSpace(p.b) }", true},

		{"func Set(b []byte) { top = &node{b: slices.Clone(b)} }", false},
		{"func Put(p *node, b []byte) { p.b = slices.Clone(b) }", false},
		{"func New(n int) *node { return &node{b: make([]byte, n), m: map[int]int{}, n: n} }", false},
		{"func Len(p *node) int { return len(p.b) + p.n + len(p.m) }", false},
		{"func Sum(p *node) (n int) { for _, x := range p.b { n += int(x) }; return }", false},
		{"func Text(p *node) string { return string(p.b) }", false},
		{"func Next(p *node) *node { return p.next }", false},
		{"func Equal(p, q *node) bool { return bytes.Equal(p.b, q.b) }", false},
		{"func New(ps ...*node) { for _, p := range ps { p.b = append(make([]byte, 0, 4), 1) } }", false},
		{"func Copy(p *node) { p.b = append([]byte(nil), p.b...) }", false},
		{"func Fill(p *node, b []byte) { copy(p.b, b); copy(b, p.b) }", false},
	} {
		src := `package p

import (
	"bytes"
	"reflect"
	"slices"
)

//lean:heap
type node struct {
	b    []byte
	m    map[int]int
	n    int
	next *node
}

var top *node

var (
	_ bytes.Buffer
	_ reflect.Kind
	_ = slices.Clone[[]byte]
)

` + tc.code + `

//lean:may_panic
//lean:ensures true
func bump() {
	if top != nil && len(top.b) > 0 {
		top.b[0] = 1
	}
}

//lean:may_panic
//lean:ensures true
func Reset() { top = &node{b: make([]byte, 1)} }

//lean:requires len(b) == 1
//lean:may_panic
//lean:ensures r == 0
func F(b []byte) (r byte) {
	b[0] = 0
	bump()
	return b[0]
}
`
		_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
		if tc.bad && (err == nil || !strings.Contains(err.Error(), "(issue #1434)")) || !tc.bad && err != nil {
			t.Errorf("%s\n\terror = %v, want an error: %v", tc.code, err, tc.bad)
		}
	}
}

// TestOmittedNodeNoVar has a variable that changes but that reaches no node, so no code of the
// model has the memory of a node that the left-out function gives away.
func TestOmittedNodeNoVar(t *testing.T) {
	for _, tc := range []struct {
		vars string
		bad  bool
	}{
		{"var count int", false},
		{"var count int\n\nvar top *node", false},
		{"var count int\n\nvar top *node\n\n//lean:ensures true\nfunc Reset() { top = &node{} }", true},
	} {
		src := `package p

//lean:heap
type node struct{ b []byte }

` + tc.vars + `

func Get(p *node) []byte { return p.b }

//lean:ensures true
func Add() { count++ }
`
		_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
		if tc.bad && (err == nil || !strings.Contains(err.Error(), "(issue #1434)")) || !tc.bad && err != nil {
			t.Errorf("%s\n\terror = %v, want an error: %v", tc.vars, err, tc.bad)
		}
	}
}
