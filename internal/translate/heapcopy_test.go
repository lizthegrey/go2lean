package translate

import (
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// TestCopiesValue has left-out code that copies a node as a value, and gives both nodes to a package
// with a variable (issue #1763). The code is in the package itself, and in one that imports it.
func TestCopiesValue(t *testing.T) {
	for _, tc := range []struct {
		name, code string
		bad        bool
	}{
		{"var copy", "func T() { a := NODE{B: make([]byte, 2)}; c := a; c.Next = &a; SET(&c) }", true},
		{"var decl copy", "func T() { a := NODE{B: make([]byte, 2)}; var c = a; c.Next = &a; SET(&c) }", true},
		{"wrap copy", "type W struct{ N NODE }\n\nfunc T() { a := W{}; a.N.B = make([]byte, 2); c := a; c.N.Next = &a.N; SET(&c.N) }", true},
		{"embed copy", "type W struct{ NODE }\n\nfunc T() { a := &W{}; a.B = make([]byte, 2); c := *a; c.Next = &a.NODE; SET(&c.NODE) }", true},
		{"embed write", "type W struct{ NODE }\n\nfunc T(b []byte) { a := &W{}; a.B = b; SET(&a.NODE) }", true},
		{"array elem", "func T() { var a [2]NODE; a[0] = NODE{B: make([]byte, 2)}; a[1] = a[0]; a[1].Next = &a[0]; SET(&a[1]) }", true},
		{"array copy", "func T() { var a [1]NODE; a[0] = NODE{B: make([]byte, 2)}; c := a; c[0].Next = &a[0]; SET(&c[0]) }", true},
		{"slice elem", "func T() { a := []NODE{{B: make([]byte, 2)}, {}}; a[1] = a[0]; a[1].Next = &a[0]; SET(&a[1]) }", true},
		{"range value", "func T() { a := []NODE{{B: make([]byte, 2)}}; for i, v := range a { v.Next = &a[i]; SET(&v) } }", true},
		{"chan", "func T() { a := NODE{B: make([]byte, 2)}; c := make(chan NODE, 1); c <- a; v := <-c; v.Next = &a; SET(&v) }", true},
		{"param by value", "func f(n NODE) *NODE { return &n }\n\nfunc T() { a := NODE{B: make([]byte, 2)}; c := f(a); c.Next = &a; SET(c) }", true},
		{"generic ptr", "func P[X any](v X) *X { return &v }\n\nfunc T() { a := NODE{B: make([]byte, 2)}; c := P(a); c.Next = &a; SET(c) }", true},
		{"append spread", "func T() { a := []NODE{{B: make([]byte, 2)}}; c := append([]NODE(nil), a...); c[0].Next = &a[0]; SET(&c[0]) }", true},
		{"copy()", "func T() { a := []NODE{{B: make([]byte, 2)}}; c := make([]NODE, 1); copy(c, a); c[0].Next = &a[0]; SET(&c[0]) }", true},
		{"slices.Clone", "func T() { a := []NODE{{B: make([]byte, 2)}}; c := slices.Clone(a); c[0].Next = &a[0]; SET(&c[0]) }", true},
		{"return value", "func g() NODE { return gn }\n\nvar gn NODE\n\nfunc T() { gn.B = make([]byte, 2); c := g(); c.Next = &gn; SET(&c) }", true},
		{"global copy", "var gn NODE\nvar hn NODE\n\nfunc T() { gn.B = make([]byte, 2); hn = gn; hn.Next = &gn; SET(&hn) }", true},
		{"init global copy", "var gn = NODE{B: make([]byte, 2)}\nvar hn = gn\n\nfunc T() { hn.Next = &gn; SET(&hn) }", true},
		{"init wrap copy", "type W struct{ N NODE }\n\nvar gn = W{NODE{B: make([]byte, 2)}}\nvar hn = gn\n\nfunc T() { hn.N.Next = &gn.N; SET(&hn.N) }", true},
		{"any copy", "func T() { a := NODE{B: make([]byte, 2)}; var x any = a; c := x.(NODE); c.Next = &a; SET(&c) }", true},
		{"lit fields", "func T() { a := NODE{B: make([]byte, 2)}; c := NODE{B: a.B}; c.Next = &a; SET(&c) }", true},
		{"closure", "func T() { a := NODE{B: make([]byte, 2)}; f := func() NODE { return a }; c := f(); c.Next = &a; SET(&c) }", true},
		{"swap", "func T() { a, c := NODE{B: make([]byte, 2)}, NODE{}; c, _ = a, 1; c.Next = &a; SET(&c) }", true},
		{"struct lit wrap", "type W struct{ N NODE }\n\nfunc T() { a := NODE{B: make([]byte, 2)}; w := W{a}; w.N.Next = &a; SET(&w.N) }", true},
		{"new(x) loop", "func T() { b := make([]byte, 2); var p *NODE; for i := 0; i < 2; i++ { p = &NODE{B: b, Next: p} }; SET(p) }", true},
		{"init loop closure", "var mk = func() []byte { return buf }\nvar buf = make([]byte, 2)\nvar n1 = &NODE{B: mk()}\nvar n2 = &NODE{B: mk(), Next: n1}\n\nfunc T() { SET(n2) }", true},
		{"append realloc", "func T() { a := []NODE{{B: make([]byte, 2)}}; p := &a[0]; a = append(a, NODE{}); a[0].Next = p; SET(&a[0]) }", true},
		{"generic two", "func D[X any](v X) (*X, *X) { w := v; return &v, &w }\n\nfunc T() { p, q := D(NODE{B: make([]byte, 2)}); p.Next = q; SET(p) }", true},
		{"generic clone", "func Cl[X any](xs []X) []X { return append([]X(nil), xs...) }\n\nfunc T() { a := []NODE{{B: make([]byte, 2)}}; c := Cl(a); c[0].Next = &a[0]; SET(&c[0]) }", true},
		{"generic clone value", "func Cl[X any](xs []X) []X { return append([]X(nil), xs...) }\n\nfunc T() { a := []NODE{{B: make([]byte, 2)}}; f := Cl[NODE]; c := f(a); c[0].Next = &a[0]; SET(&c[0]) }", true},
		{"generic method", "type St[X any] struct{ xs []X }\n\nfunc (s *St[X]) Dup() { s.xs = append(s.xs, s.xs[0]) }\n\nfunc T() { a := &St[NODE]{xs: []NODE{{B: make([]byte, 2)}}}; a.Dup(); a.xs[1].Next = &a.xs[0]; SET(&a.xs[1]) }", true},
		{"generic array ptr", "func Cp[X any](p, q *X) { *p = *q }\n\ntype W struct{ N NODE }\n\nfunc T() { a, c := &W{NODE{B: make([]byte, 2)}}, &W{}; Cp(c, a); c.N.Next = &a.N; SET(&c.N) }", true},
		{"assert twice", "func T() { var x any = NODE{B: make([]byte, 2)}; a := x.(NODE); c := x.(NODE); c.Next = &a; SET(&c) }", true},
		{"type switch", "func T() { var x any = NODE{B: make([]byte, 2)}; switch a := x.(type) { case NODE: switch c := x.(type) { case NODE: c.Next = &a; SET(&c) } } }", true},
		{"for var", "func T() { var ps []*NODE; for n := (NODE{B: make([]byte, 2)}); len(ps) < 2; { ps = append(ps, &n) }; ps[0].Next = ps[1]; SET(ps[0]) }", true},
		{"map value", "func T() { m := map[int]NODE{1: {B: make([]byte, 2)}}; a := m[1]; c := m[1]; c.Next = &a; SET(&c) }", true},
		{"value method", "type W struct{ N NODE }\n\nfunc (w W) P() *NODE { return &w.N }\n\nfunc T() { w := W{NODE{B: make([]byte, 2)}}; c := w.P(); c.Next = &w.N; SET(c) }", true},
		{"method expr", "type W struct{ N NODE }\n\nfunc (w W) P() *NODE { return &w.N }\n\nfunc T() { w := W{NODE{B: make([]byte, 2)}}; c := W.P(w); c.Next = &w.N; SET(c) }", true},
		{"deref wrap", "type W struct{ N NODE }\n\nfunc T() { a := &W{NODE{B: make([]byte, 2)}}; c := *a; c.N.Next = &a.N; SET(&c.N) }", true},
		{"array of wrap", "type W struct{ N [1]NODE }\n\nfunc T() { a := W{[1]NODE{{B: make([]byte, 2)}}}; c := a.N; c[0].Next = &a.N[0]; SET(&c[0]) }", true},
		{"slices.Insert", "func T() { a := []NODE{{B: make([]byte, 2)}}; c := slices.Insert(a, 0, NODE{}); c[1].Next = &a[0]; SET(&c[1]) }", true},
		{"slices.Values", "func T() { a := []NODE{{B: make([]byte, 2)}}; for v := range slices.Values(a) { v.Next = &a[0]; SET(&v) } }", true},
		{"append any", "func T() { a := NODE{B: make([]byte, 2)}; xs := append([]any(nil), a); c := xs[0].(NODE); c.Next = &a; SET(&c) }", true},
		{"chan wrap", "type W struct{ N NODE }\n\nfunc T() { a := W{NODE{B: make([]byte, 2)}}; ch := make(chan W, 1); ch <- a; c := <-ch; c.N.Next = &a.N; SET(&c.N) }", true},
		{"func value", "func T() { a := NODE{B: make([]byte, 2)}; f := func(n NODE) *NODE { return &n }; c := f(a); c.Next = &a; SET(c) }", true},
		{"conv", "type M NODE\n\nfunc T() { a := M{B: make([]byte, 2)}; c := a; c.Next = (*NODE)(&a); SET((*NODE)(&c)) }", true},
		{"same fields", "type M struct { B []byte; BB int; N int; Next *NODE }\n\ntype W struct{ m M }\n\nfunc T() { SET(nil); a := W{}; c := a; _ = c }", false},
		{"ok wrap pointer", "type W struct{ N NODE }\n\nfunc T() { w := &W{}; w.N.B = make([]byte, 2); SET(&w.N) }", false},
		{"ok wrap of pointer", "type W struct{ p *NODE }\n\nfunc T() { w := W{&NODE{B: make([]byte, 2)}}; v := w; SET(v.p) }", false},
		{"ok slice of pointers", "func T() { ps := []*NODE{{B: make([]byte, 2)}, {}}; qs := slices.Clone(ps); for _, p := range qs { SET(p) }; ps = append(ps, qs...); ps[0] = ps[1] }", false},
		{"ok field read", "type W struct{ N NODE; n int }\n\nfunc T() { w := W{n: 1}; if w.n > w.N.N { SET(&w.N) } }", false},
		{"ok range key", "func T() { a := make([]NODE, 2); for i := range a { SET(&a[i]) }; for i, _ := range a { a[i].N = 1 } }", false},
		{"ok returned literal", "func mk() NODE { return NODE{B: []byte{1}} }\n\nfunc T() { n := mk(); SET(&n) }", false},
		{"ok wrap literal", "type W struct{ N NODE }\n\nfunc T() { w := []W{{N: NODE{N: 1}}}; SET(&w[0].N) }", false},
		{"ok pointer generic", "func Id[X any](x X) X { return x }\n\nfunc T() { SET(Id(&NODE{N: 1})) }", false},
		{"ok one value", "func T() { a := NODE{B: make([]byte, 2)}; SET(&a) }", false},
		{"ok two", "func T() { SET(&NODE{B: make([]byte, 2), Next: &NODE{B: []byte{1}}}) }", false},
		{"ok returned local", "func mk() NODE { var n NODE; n.B = make([]byte, 1); return n }\n\nfunc T() { n := mk(); SET(&n) }", false},
		{"ok returned named result", "func mk() (n NODE) { n.B = make([]byte, 1); return n }\n\nfunc T() { n := mk(); SET(&n) }", false},
		{"ok reset", "func T(p *NODE) { var z NODE; *p = z; SET(p) }", false},
		{"returned with address", "func mk() (NODE, *NODE) { var n NODE; n.B = make([]byte, 1); return n, &n }\n\nfunc T() { n, p := mk(); n.Next = p; SET(&n) }", true},
		{"returned with address before", "func mk(f func(*NODE)) NODE { var n NODE; n.B = make([]byte, 1); f(&n); return n }\n\nfunc T() { n := mk(SET); SET(&n) }", true},
		{"returned twice", "func mk() (NODE, NODE) { var n NODE; n.B = make([]byte, 1); return n, n }\n\nfunc T() { n, m := mk(); n.Next = &m; SET(&n) }", true},
		{"returned with defer", "func mk() (r NODE) { var n NODE; n.B = make([]byte, 1); defer func() { n.Next = &r; SET(&n) }(); return n }\n\nfunc T() { _ = mk() }", true},
		{"returned with slice", "func mk() ([1]NODE, []NODE) { var n [1]NODE; n[0].B = make([]byte, 1); return n, n[:] }\n\nfunc T() { n, p := mk(); n[0].Next = &p[0]; SET(&n[0]) }", true},
		{"returned twice to a call", "func mk() (NODE, NODE) { var n NODE; n.B = make([]byte, 1); return n, n }\n\nfunc two(n, m NODE) { n.Next = &m; SET(&n) }\n\nfunc T() { two(mk()) }", true},
		{"named result with address, bare return", "func mk() (r NODE) { r.B = make([]byte, 1); SET(&r); return }\n\nfunc T() { n := mk(); n.Next = &n; SET(&n) }", true},
		{"named result with address, return of a literal", "func mk() (r NODE) { SET(&r); return NODE{B: make([]byte, 1)} }\n\nfunc T() { n := mk(); SET(&n) }", true},
		{"named result of a literal with address", "func T() { mk := func() (r NODE) { SET(&r); return NODE{B: make([]byte, 1)} }; n := mk(); SET(&n) }", true},
		{"named result in a deferred literal", "func mk() (r NODE) { defer func() { SET(&r) }(); return NODE{B: make([]byte, 1)} }\n\nfunc T() { n := mk(); SET(&n) }", true},
		{"ok named result of a literal", "func T() { mk := func() (r NODE) { r.B = make([]byte, 1); return r }; n := mk(); SET(&n) }", false},
		{"ok named result, bare return", "func mk() (r NODE) { r.B = make([]byte, 1); return }\n\nfunc T() { n := mk(); SET(&n) }", false},
		{"wrapped, asserted twice", "type W struct{ N NODE }\n\nfunc T() { var x any = W{NODE{B: make([]byte, 1)}}; a := x.(W); c := x.(W); c.N.Next = &a.N; SET(&c.N) }", true},
		{"wrapped, type switch", "type W struct{ N NODE }\n\nfunc T() { var x any = W{NODE{B: make([]byte, 1)}}; var ps []*NODE; for range 2 { switch a := x.(type) { case W: ps = append(ps, &a.N) } }; ps[0].Next = ps[1]; SET(ps[0]) }", true},
		{"wrapped result of a literal", "type W struct{ N NODE }\n\nfunc T() { mk := func() (r W) { SET(&r.N); r.N.B = make([]byte, 1); return }; c := mk(); SET(&c.N) }", true},
		{"wrapped, returned twice", "type W struct{ N NODE }\n\nfunc mk() (W, W) { var w W; w.N.B = make([]byte, 1); return w, w }\n\nfunc T() { a, c := mk(); c.N.Next = &a.N; SET(&c.N) }", true},
		{"wrapped, returned with a literal", "type W struct{ N NODE }\n\nfunc mk() (W, func()) { var w W; w.N.B = make([]byte, 1); return w, func() { SET(&w.N) } }\n\nfunc T() { c, f := mk(); f(); SET(&c.N) }", true},
		{"wrapped, returned with a slice", "type W struct{ N NODE }\n\nfunc mk() ([1]W, []W) { var w [1]W; w[0].N.B = make([]byte, 1); return w, w[:] }\n\nfunc T() { a, c := mk(); c[0].N.Next = &a[0].N; SET(&c[0].N) }", true},
		{"wrapped, returned after a method", "type W struct{ N NODE }\n\nfunc (w *W) set() { SET(&w.N) }\n\nfunc mk() W { var w W; w.N.B = make([]byte, 1); w.set(); return w }\n\nfunc T() { c := mk(); SET(&c.N) }", true},
		{"wrapped, function for a generic one", "type W struct{ N NODE }\n\nfunc two[X any](f func() X) (X, X) { x := f(); return x, x }\n\nfunc T() { a, c := two(func() W { return W{NODE{B: make([]byte, 1)}} }); c.N.Next = &a.N; SET(&c.N) }", true},
		{"ok blank", "type W struct{ N NODE }\n\nfunc T() { w := W{NODE{B: make([]byte, 1)}}; _ = w; SET(&w.N) }", false},
		{"value method through a pointer", "type W struct{ N NODE }\n\nfunc (w W) Me() *W { return &w }\n\nfunc T() { w := &W{NODE{B: make([]byte, 2)}}; x := w.Me(); link(&w.N, &x.N) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"value method through an interface", "type W struct{ N NODE }\n\ntype I interface{ Me() *W }\n\nfunc (w W) Me() *W { return &w }\n\nfunc T() { var s I = W{NODE{B: make([]byte, 2)}}; link(&s.Me().N, &s.Me().N) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"value method of a pointer in an interface", "type W struct{ N NODE }\n\ntype I interface{ Me() *W }\n\nfunc (w W) Me() *W { return &w }\n\nfunc T() { var s I = &W{NODE{B: make([]byte, 2)}}; link(&s.Me().N, &s.Me().N) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"method value of a literal", "type W struct{ N NODE }\n\nfunc (w W) Me() *W { return &w }\n\nfunc T() { f := W{NODE{B: make([]byte, 2)}}.Me; link(&f().N, &f().N) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"value method that returns the receiver", "type W struct{ N NODE }\n\nfunc (w W) Me() W { return w }\n\nfunc T() { w := &W{NODE{B: make([]byte, 2)}}; x := w.Me(); link(&w.N, &x.N) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"value method for the library", "type W struct{ N NODE }\n\nvar ps []*NODE\n\nfunc (w W) Error() string { ps = append(ps, &w.N); return \"\" }\n\nfunc T() { var e error = W{NODE{B: make([]byte, 2)}}; println(errors.Join(e, e).Error()); link(ps[0], ps[1]) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"value method with a function literal", "type W struct{ N NODE }\n\nfunc (w W) Me() func() *NODE { return func() *NODE { return &w.N } }\n\nfunc T() { w := &W{NODE{B: make([]byte, 2)}}; link(&w.N, w.Me()()) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"value method, embedded pointer", "type W struct{ N NODE }\n\ntype P struct{ *W }\n\nfunc (w W) Me() *W { return &w }\n\nfunc T() { p := P{&W{NODE{B: make([]byte, 2)}}}; x := p.Me(); link(&p.N, &x.N) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"value method of an embedded type", "type W struct{ N NODE }\n\ntype O struct{ W }\n\nfunc (w W) Me() *W { return &w }\n\nfunc T() { p := &O{W{NODE{B: make([]byte, 2)}}}; x := p.Me(); link(&p.N, &x.N) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"slice to an array", "func T() { s := []NODE{{B: make([]byte, 2)}}; a := [1]NODE(s); link(&a[0], &s[0]) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"slice to an array of a struct", "type W struct{ N NODE }\n\ntype A [1]W\n\nfunc T() { s := []W{{NODE{B: make([]byte, 2)}}}; a := A(s); link(&a[0].N, &s[0].N) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"generic result", "var st = map[string]any{}\n\nfunc Get[X any](k string) X { return st[k].(X) }\n\nfunc T() { st[\"a\"] = NODE{B: make([]byte, 2)}; p := Get[NODE](\"a\"); q := Get[NODE](\"a\"); link(&p, &q) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"generic pointer result", "var st any\n\nfunc Get[X any]() *X { x := st.(X); return &x }\n\nfunc T() { st = NODE{B: make([]byte, 2)}; link(Get[NODE](), Get[NODE]()) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"generic result of a wrapped one", "type W struct{ N NODE }\n\nvar st any\n\nfunc Get[X any]() *X { x := st.(X); return &x }\n\nfunc T() { st = W{NODE{B: make([]byte, 2)}}; link(&Get[W]().N, &Get[W]().N) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"generic function result", "var st any\n\nfunc Get[X any]() func() *X { return func() *X { x := st.(X); return &x } }\n\nfunc T() { st = NODE{B: make([]byte, 2)}; f := Get[NODE](); link(f(), f()) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"method of a generic type", "type C[X any] struct{ v any }\n\nfunc (c *C[X]) Get() *X { x := c.v.(X); return &x }\n\nfunc T() { c := &C[NODE]{NODE{B: make([]byte, 2)}}; link(c.Get(), c.Get()) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"generic callback", "var st any\n\nfunc Each[X any](f func(*X)) { x := st.(X); f(&x) }\n\nfunc T() { st = NODE{B: make([]byte, 2)}; var ps []*NODE; g := func(p *NODE) { ps = append(ps, p) }; Each(g); Each(g); link(ps[0], ps[1]) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"generic global", "var st any\n\ntype H[X any] struct{ p *X }\n\nfunc (h *H[X]) Fill() { x := st.(X); h.p = &x }\n\nfunc T() { st = NODE{B: make([]byte, 2)}; var a, c H[NODE]; a.Fill(); c.Fill(); link(a.p, c.p) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"map with ok", "func T() { m := map[string]NODE{\"a\": {B: make([]byte, 2)}}; p, _ := m[\"a\"]; q, _ := m[\"a\"]; link(&p, &q) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"map with ok in a var", "func T() { m := map[string]NODE{\"a\": {B: make([]byte, 2)}}; var p, _ = m[\"a\"]; var q, _ = m[\"a\"]; link(&p, &q) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"map with ok in an if", "type W struct{ N NODE }\n\nfunc T() { m := map[string]W{\"a\": {NODE{B: make([]byte, 2)}}}; if p, ok := m[\"a\"]; ok { if q, ok := m[\"a\"]; ok { link(&p.N, &q.N) } } }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"ok map, only ok", "func T() { m := map[string]NODE{\"a\": {B: make([]byte, 2)}}; if _, ok := m[\"a\"]; ok { SET(nil) } }", false},
		{"ok value method that reads", "type W struct{ N NODE }\n\nfunc (w W) Len() int { return len(w.N.B) }\n\nfunc T() { SET(&NODE{B: make([]byte, 2)}); println(W{}.Len()) }", false},
		{"ok generic of pointers", "func Get[X any](v any) X { return v.(X) }\n\nfunc T() { n := &NODE{B: make([]byte, 2)}; SET(Get[*NODE](n)) }", false},
		{"ok atomic.Pointer", "var ap atomic.Pointer[NODE]\n\nfunc T() { ap.Store(&NODE{B: make([]byte, 2)}); SET(ap.Load()) }", false},
		{"errors.As", "type W struct{ N NODE }\n\nfunc (w W) Error() string { return \"\" }\n\nfunc T() { var e error = W{NODE{B: make([]byte, 2)}}; var a, c W; errors.As(e, &a); errors.As(e, &c); link(&a.N, &c.N) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"errors.As with new", "type W struct{ N NODE }\n\nfunc (w W) Error() string { return \"\" }\n\nfunc T() { var e error = W{NODE{B: make([]byte, 2)}}; a, c := new(W), new(W); errors.As(e, a); errors.As(e, c); link(&a.N, &c.N) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"errors.As in a helper", "type W struct{ N NODE }\n\nfunc (w W) Error() string { return \"\" }\n\nfunc as(e error, p any) { errors.As(e, p) }\n\nfunc T() { var e error = W{NODE{B: make([]byte, 2)}}; var a, c W; as(e, &a); as(e, &c); link(&a.N, &c.N) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"errors.As in a generic helper", "type W struct{ N NODE }\n\nfunc (w W) Error() string { return \"\" }\n\nfunc as[X error](e error) *X { var x X; errors.As(e, &x); return &x }\n\nfunc T() { var e error = W{NODE{B: make([]byte, 2)}}; a, c := as[W](e), as[W](e); link(&a.N, &c.N) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"errors.As as a value", "type W struct{ N NODE }\n\nfunc (w W) Error() string { return \"\" }\n\nfunc T() { var e error = W{NODE{B: make([]byte, 2)}}; var a, c W; f := errors.As; f(e, &a); f(e, &c); link(&a.N, &c.N) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"ok errors.As to an interface", "type W struct{ N NODE }\n\nfunc (w W) Error() string { return \"\" }\n\ntype I interface{ error; Me() *NODE }\n\nfunc (w W) Me() *NODE { return nil }\n\nfunc T() { var e error = W{NODE{B: make([]byte, 2)}}; var i I; errors.As(e, &i); SET(i.Me()) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", false},
		{"generic copy of its own variable", "func D[X any](f func(*X)) func() *X { var v X; f(&v); return func() *X { c := v; return &c } }\n\nfunc T() { g := D(func(p *NODE) { p.B = make([]byte, 2) }); link(g(), g()) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"generic copy with a method", "type W struct{ N NODE }\n\nfunc (w *W) Fill() { w.N.B = make([]byte, 2) }\n\nfunc D[X any, P interface{ *X; Fill() }]() (*X, *X) { var v X; P(&v).Fill(); c := v; return &v, &c }\n\nfunc T() { p, q := D[W](); link(&p.N, &q.N) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"generic struct with a parameter", "type G[X any] struct{ v X }\n\nfunc D[X any](f func(*X)) (*X, *X) { var g G[X]; f(&g.v); h := g; return &g.v, &h.v }\n\nfunc T() { p, q := D(func(p *NODE) { p.B = make([]byte, 2) }); link(p, q) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"generic array", "func D[X any](f func(*X)) (*X, *X) { var g [1]X; f(&g[0]); h := g; return &g[0], &h[0] }\n\nfunc T() { p, q := D(func(p *NODE) { p.B = make([]byte, 2) }); link(p, q) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"generic range", "func D[X any](f func(*X)) []*X { xs := make([]X, 1); f(&xs[0]); out := []*X{&xs[0]}; for _, x := range xs { out = append(out, &x) }; return out }\n\nfunc T() { p := D(func(p *NODE) { p.B = make([]byte, 2) }); link(p[0], p[1]) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"generic append", "func D[X any](f func(*X)) (*X, *X) { xs := make([]X, 1, 1); f(&xs[0]); p := &xs[0]; xs = append(xs, xs...); return p, &xs[0] }\n\nfunc T() { p, q := D(func(p *NODE) { p.B = make([]byte, 2) }); link(p, q) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"generic map with ok", "func D[X any](f func(*X)) (*X, *X) { m := map[int]X{}; var v X; f(&v); m[0] = v; a, _ := m[0]; c, _ := m[0]; return &a, &c }\n\nfunc T() { p, q := D(func(p *NODE) { p.B = make([]byte, 2) }); link(p, q) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"generic value receiver", "type G[X any] struct{ v X }\n\nfunc (g G[X]) P() *X { return &g.v }\n\nfunc D[X any](f func(*X)) (*X, *X) { g := new(G[X]); f(&g.v); return g.P(), g.P() }\n\nfunc T() { p, q := D(func(p *NODE) { p.B = make([]byte, 2) }); link(p, q) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"generic named result", "var keep any\n\nfunc mk[X any](f func(*X)) (r X) { keep = &r; f(&r); return }\n\nfunc T() { n := mk(func(p *NODE) { p.B = make([]byte, 2) }); link(keep.(*NODE), &n) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"generic loop variable", "func D[X any](f func(*X)) []*X { var out []*X; for v, i := *new(X), 0; i < 2; i++ { if i == 0 { f(&v) }; out = append(out, &v) }; return out }\n\nfunc T() { p := D(func(p *NODE) { p.B = make([]byte, 2) }); link(p[0], p[1]) }\n\nfunc link(p, q *NODE) { p.Next = q; SET(p) }", true},
		{"ok generic of pointers that copies", "func first[X any](xs []X) X { x := xs[0]; return x }\n\nfunc T() { SET(first([]*NODE{{B: make([]byte, 2)}})) }", false},
		{"ok generic of pointers beside atomic.Pointer", "func first[X any](xs []X) X { x := xs[0]; return x }\n\nvar ap atomic.Pointer[NODE]\n\nfunc T() { ap.Store(first([]*NODE{{B: make([]byte, 2)}})); SET(ap.Load()) }", false},
		{"ok errors.As", "type E struct{ n *NODE }\n\nfunc (e E) Error() string { return \"\" }\n\nfunc T() { var e E; if errors.As(errors.New(\"x\"), &e) { SET(e.n) } }", false},
		{"ok errors.As of a pointer", "type W struct{ N NODE }\n\nfunc (w *W) Error() string { return \"\" }\n\nfunc T() { var e *W; if errors.As(errors.New(\"x\"), &e) { SET(&e.N) } }", false},
	} {
		code := func(node, set string) string {
			imports := ""
			for _, path := range []string{"errors", "slices", "sync/atomic"} {
				if strings.Contains(tc.code, filepath.Base(path)+".") {
					imports += "import \"" + path + "\"\n"
				}
			}
			return imports + "\n" + strings.ReplaceAll(strings.ReplaceAll(tc.code, "NODE", node), "SET", set) + "\n"
		}
		for where, files := range map[string]map[string]string{
			"in k":   {"k/more.go": "package k\n\n" + code("Node", "Set")},
			"in app": {"app/a.go": "package app\n\nimport \"m/k\"\n" + code("k.Node", "k.Set")},
		} {
			t.Run(tc.name+" "+where, func(t *testing.T) {
				files["go.mod"], files["k/k.go"] = "module m\n\ngo 1.24\n", indirectNode
				_, err := Dir(filepath.Join(writeFiles(t, files), "k"), Options{})
				if tc.bad != (err != nil) || err != nil && !regexp.MustCompile(`issue #(1532|1434)\)`).MatchString(err.Error()) {
					t.Errorf("error = %v, want an error: %v", err, tc.bad)
				}
			})
		}
	}
}
