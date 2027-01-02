package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestTrustedForge has bodies of trusted functions, and tells if each can make a pointer
// from a number (issue #910).
func TestTrustedForge(t *testing.T) {
	for _, tc := range []struct {
		code string
		bad  bool
	}{
		{"func T(a int) { *(*byte)(unsafe.Pointer(uintptr(a))) = 7 }", true},
		{"func T(a uintptr) { *(*byte)(unsafe.Pointer(a)) = 7 }", true},
		{"func T(a uintptr) { u := a + 8; *(*byte)(unsafe.Pointer(u)) = 7 }", true},
		{"func T() { *(*byte)(unsafe.Pointer(uintptr(keep))) = 7 }", true},
		{"func T(a [1]int) { *(*byte)(unsafe.Pointer(uintptr(a[0]))) = 7 }", true},
		{"func T(p *int) { u := uintptr(unsafe.Pointer(p)); u = uintptr(*p); *(*byte)(unsafe.Pointer(u)) = 7 }", true},
		{"func T(p *int, a uintptr) { *(*byte)(unsafe.Pointer(a - uintptr(unsafe.Pointer(p)))) = 7 }", true},
		{"func T(p *int) { u := uintptr(unsafe.Pointer(p)); set(&u); *(*byte)(unsafe.Pointer(u)) = 7 }\n\nfunc set(u *uintptr) { *u = 0 }", true},
		{"func T(p *int) { f := func(u uintptr) { *(*byte)(unsafe.Pointer(u)) = 7 }; f(uintptr(*p)) }", true},
		{"func T(p *int) { f := func(u uintptr) { *(*byte)(unsafe.Pointer(u)) = 7; u = uintptr(unsafe.Pointer(p)) }; f(uintptr(*p)) }", true},
		{"func T(a int) { **(**byte)(unsafe.Pointer(&a)) = 7 }", true},
		{"func T(a int) { p := unsafe.Pointer(&a); **(**byte)(p) = 7 }", true},
		{"func T(a []uint64) { (*(*[]byte)(unsafe.Pointer(&a[0])))[0] = 7 }", true},
		{"func T(a []uint64) { (*(*struct{ s []byte })(unsafe.Add(unsafe.Pointer(&a[0]), 8))).s[0] = 7 }", true},
		{"func T(a int) { h := reflect.SliceHeader{Data: uintptr(a), Len: 1, Cap: 1}; (*(*[]byte)(unsafe.Pointer(&h)))[0] = 7 }", true},
		{"func T(a int) int { return int((*(*string)(unsafe.Pointer(&[2]int{a, 1})))[0]) }", true},

		// A function value from other code.
		{"func T(a uintptr) { poke(a) }\n\nvar poke = func(a uintptr) { *(*byte)(unsafe.Pointer(a)) = 7 }", true},
		{"func T(a uintptr) { poke(a) }\n\nvar poke func(uintptr)\n\nfunc init() { poke = func(a uintptr) { *(*byte)(unsafe.Pointer(a)) = 7 } }", true},
		{"func T(a uintptr) { poke[0](a) }\n\nvar poke = []func(uintptr){put}\n\nfunc put(a uintptr) { *(*byte)(unsafe.Pointer(a)) = 7 }", true},
		{"func T(a uintptr) { poke.f(a) }\n\nvar poke = struct{ f func(uintptr) }{put}\n\nfunc put(a uintptr) { put2(a) }\n\nfunc put2(a uintptr) { *(*byte)(unsafe.Pointer(a)) = 7 }", true},
		{"func T(a uintptr) { get()(a) }\n\nfunc get() func(uintptr) { return poke }\n\nvar poke = func(a uintptr) { *(*byte)(unsafe.Pointer(a)) = 7 }", true},
		{"func T(a uintptr) { poke(a) }\n\nvar poke = put[int]\n\nfunc put[T any](a uintptr) { *(*T)(unsafe.Pointer(a)) = *new(T) }", true},
		{"func T(a uintptr) { f := poke; f(a) }\n\nvar poke = func(a uintptr) { *(*byte)(unsafe.Pointer(a)) = 7 }", true},

		{"func T(a uintptr) { f := func(uintptr) {}; f(a) }\n\nvar poke = func(a uintptr) { *(*byte)(unsafe.Pointer(a)) = 7 }", false},
		{"func T(a int) { read(a) }\n\nvar read = func(a int) {}\n\nvar poke = func(a uintptr) { *(*byte)(unsafe.Pointer(a)) = 7 }", false},
		{"func T(p *int) { *(*byte)(unsafe.Pointer(uintptr(unsafe.Pointer(p)) + 1)) = 7 }", false},
		{"func T(p *int) { u := uintptr(unsafe.Pointer(p)); u += 1; *(*byte)(unsafe.Pointer(u)) = 7 }", false},
		{"func T(p *int) { n := int(uintptr(unsafe.Pointer(p))); *(*byte)(unsafe.Pointer(uintptr(n))) = 7 }", false},
		{"func T(p *int) { *(*byte)(unsafe.Pointer(1 + uintptr(unsafe.Pointer(p)))) = 7 }", false},
		{"func T(p *int) { *(*byte)(unsafe.Pointer(reflect.ValueOf(p).Pointer())) = 7 }", true}, // p can point to a pointer
		{"func T(p *int) byte { return *(*byte)(unsafe.Pointer(reflect.ValueOf(p).Pointer())) }", false},
		{"func T() bool { return unsafe.Pointer(uintptr(0)) == nil }", false},
		{"func T(s []byte) int { return *(*int)(unsafe.Pointer(&s)) }", false},
		{"func T(s []byte) int { return (*[3]int)(unsafe.Pointer(&s))[1] }", false},
		{"func T(s []byte) int { return len(*(*string)(unsafe.Pointer(&s))) }", false},
		{"func T(s []byte) int { p := unsafe.Pointer(&s); return len(*(*string)(p)) }", false},
		{"func T(s []uint32) byte { return *(*byte)(unsafe.Add(unsafe.Pointer(&s[0]), 1)) }", false},

		// The words of the two types (trustedlayout.go).
		{"func T(a int) { var p *byte; *(*uintptr)(unsafe.Pointer(&p)) = uintptr(a); *p = 7 }", true},
		{"func T(a int) { var p *byte; *(*uintptr)(unsafe.Pointer(&p))++; *p = 7 }", true},
		{"func T(a []uintptr) { var p *byte; for _, *(*uintptr)(unsafe.Pointer(&p)) = range a { *p = 7 } }", true},
		{"func T(a int) { var s []byte; h := (*reflect.SliceHeader)(unsafe.Pointer(&s)); h.Data = uintptr(a); h.Len = 1; h.Cap = 1; s[0] = 7 }", true},
		{"func T(a int) { var p unsafe.Pointer; atomic.StoreUintptr((*uintptr)(unsafe.Pointer(&p)), uintptr(a)); *(*byte)(p) = 7 }", true},
		{"func T(a int) { var p unsafe.Pointer; (*atomic.Uintptr)(unsafe.Pointer(&p)).Store(uintptr(a)); *(*byte)(p) = 7 }", true},
		{"func T(a int) { var p *byte; b := (*[8]byte)(unsafe.Pointer(&p)); for i := range b { b[i] = byte(a >> (8 * i)) }; *p = 7 }", true},
		{"func T(a []byte) { var p *byte; copy((*[8]byte)(unsafe.Pointer(&p))[:], a); *p = 7 }", true},
		{"func T(a []byte) { var p *byte; copy((*(*[8]byte)(unsafe.Pointer(&p)))[:], a); *p = 7 }", true},
		{"func T() uintptr { var p *byte; q := (*uintptr)(unsafe.Pointer(&p)); r := q; return *r }", false},
		{"func T(a []byte) { var p *byte; copy(unsafe.Slice((*byte)(unsafe.Pointer(&p)), 8), a); *p = 7 }", true},
		{"func T(a int) { var p *byte; q := &(*[1]uintptr)(unsafe.Pointer(&p))[0]; *q = uintptr(a); *p = 7 }", true},
		{"func T(a int) { var p *byte; q := (*uintptr)(unsafe.Pointer(&p)); r := q; *r = uintptr(a); *p = 7 }", true},
		{"func T(a int) { var p *byte; set(unsafe.Pointer(&p), a); *p = 7 }\n\nfunc set(q unsafe.Pointer, a int) { *(*int)(q) = a }", true},
		{"func T(a int) { s := struct{ p *byte; n int }{nil, a}; **(**byte)(unsafe.Add(unsafe.Pointer(&s), 8)) = 7 }", true},
		{"func T(a int) { s := struct{ p *byte; n int }{nil, a}; **(**byte)(unsafe.Pointer(uintptr(unsafe.Pointer(&s)) + unsafe.Offsetof(s.n))) = 7 }", true},
		{"func T(a int) { s := struct{ p *byte; n int }{nil, a}; q := unsafe.Pointer(&s); for range 1 { q = unsafe.Add(q, 8) }; **(**byte)(q) = 7 }", true},
		{"func T(a int) { s := struct{ p *byte; n int }{nil, a}; u := uintptr(unsafe.Pointer(&s)); u += 8; **(**byte)(unsafe.Pointer(u)) = 7 }", true},
		{"func T(a int) { s := struct{ p *byte; n int }{nil, a}; **(**byte)(unsafe.Pointer(&s.n)) = 7 }", true},
		{"func T(a int) { s := struct{ n int; p *byte }{}; *(*int)(unsafe.Add(unsafe.Pointer(&s.n), 8)) = a; *s.p = 7 }", true},
		{"func T(a int) { s := struct{ n int; p *byte }{}; unsafe.Slice(&s.n, 2)[1] = a; *s.p = 7 }", true},
		{"func T(p *int) byte { return **to[**byte](unsafe.Pointer(p)) }\n\nfunc to[P ~**byte](p unsafe.Pointer) P { return P(p) }", true},
		{"func T(a int) { s := struct{ n int; p *byte }{}; q := &s.n; *(*int)(unsafe.Add(unsafe.Pointer(q), 8)) = a; *s.p = 7 }", true},
		{"func T(a int) { pa := &a; ***(***byte)(unsafe.Pointer(&pa)) = 7 }", true},
		{"func T(a int) { var p *byte; q := &p; **(**uintptr)(unsafe.Pointer(&q)) = uintptr(a); *p = 7 }", true},
		{"func T(a int) { var v any = &a; **(*[2]**byte)(unsafe.Pointer(&v))[1] = 7 }", true},
		{"func T(a int) { var p *byte; reflect.NewAt(reflect.TypeOf(uintptr(0)), unsafe.Pointer(&p)).Elem().SetUint(uint64(a)); *p = 7 }", true},
		{"func T(a int, i int) { s := []string{\"a\"}; *(*int)(unsafe.Add(unsafe.Pointer(&s[0]), i*8)) = a; println(s[0]) }", true},
		{"func T(a int) { var p *byte; q := unsafe.Pointer(&a); *(*unsafe.Pointer)(unsafe.Pointer(&p)) = q; *p = 7 }", true},
		{"func T(s []byte) int { h := (*reflect.SliceHeader)(unsafe.Pointer(&s)); return h.Len + h.Cap }", false},
		{"func T(b []byte) string { return *(*string)(unsafe.Pointer(&b)) }", false},
		{"func T(s string) byte { b := *(*[]byte)(unsafe.Pointer(&struct{ s string; n int }{s, len(s)})); return b[0] }", true}, // b[0] = 7 would write the string
		{"func T(s []string, i int) int { return len(*(*string)(unsafe.Add(unsafe.Pointer(&s[0]), i*16))) }", false},
		{"func T(s []string, i int) int { return len(*(*string)(unsafe.Pointer(uintptr(unsafe.Pointer(&s[0])) + uintptr(i)*unsafe.Sizeof(s[0])))) }", false},
		{"func T(a int) int { s := struct{ p *byte; n int }{nil, a}; *(*int)(unsafe.Add(unsafe.Pointer(&s), 8)) = 1; return s.n }", false},
		{"func T(i int) uint64 { s := struct{ a [4]uint64; p *byte }{}; *(*uint32)(unsafe.Pointer(&s.a[i&3])) = 1; return s.a[0] }", false},
		{"func T(b []byte) uint32 { return (*[1 << 28]uint32)(unsafe.Pointer(&b[0]))[:1][0] }", false},
		{"func T(b []byte) uint32 { return unsafe.Slice((*uint32)(unsafe.Pointer(&b[0])), len(b)/4)[0] }", false},
		{"func T(n uint32) byte { b := (*[4]byte)(unsafe.Pointer(&n)); b[0] = 1; return b[1] }", false},
		{"func T(p unsafe.Pointer) int { return *(*int)(p) }", false},
		{"func T(a int) { s := struct{ p *byte; n int }{nil, a}; q := (*struct{ p *byte; n int })(unsafe.Add(unsafe.Pointer(&s), 8)); *q.p = 7 }", true},
		{"func T() { var ps [2]*byte; **(**byte)(unsafe.Add(unsafe.Pointer(&ps), 4)) = 7 }", true},
		{"func T(a uintptr) { var ps [2]*byte; var q *struct{ p *byte; n uintptr }; *(***byte)(unsafe.Pointer(&q)) = &ps[0]; q.n = a; *ps[1] = 7 }", true},
		{"func T(a int) { var p *byte; func() { *(*uintptr)(unsafe.Pointer(&p)) = uintptr(a) }(); *p = 7 }", true},
		{"func T(a int) { var p *byte; (*cell)(unsafe.Pointer(&p)).set(a); *p = 7 }\n\ntype cell struct{ n int }\n\nfunc (c *cell) set(a int) { c.n = a }", true},
		{"func T(a int) { var p *byte; f := (*cell)(unsafe.Pointer(&p)).set; f(a); *p = 7 }\n\ntype cell struct{ n int }\n\nfunc (c *cell) set(a int) { c.n = a }", true},
		{"func T(a int) { var p *byte; v := any((*int)(unsafe.Pointer(&p))); *v.(*int) = a; *p = 7 }", true},
		{"func T(a int) { var p *byte; *as(&p) = a; *p = 7 }\n\nfunc as(p **byte) *int { return (*int)(unsafe.Pointer(p)) }", true},
		{"func T(a int) { var p *byte; c := struct{ q *int }{(*int)(unsafe.Pointer(&p))}; *c.q = a; *p = 7 }", true},
		{"func T(a int) { var p *byte; x := 0; x, *(*int)(unsafe.Pointer(&p)) = 1, a; *p = byte(x) }", true},
		{"func T(a int) { var p *byte; put(&p, a); *p = 7 }\n\nfunc put[T any](p *T, a int) { *(*int)(unsafe.Pointer(p)) = a }", true},
		{"func T(a int) { b := box[int]{a}; **(**byte)(unsafe.Pointer(&b)) = 7 }\n\ntype box[T any] struct{ v T }", true},
		{"func T(a int) { type L struct{ p *byte }; var l L; *(*int)(unsafe.Pointer(&l)) = a; *l.p = 7 }", true},
		{"func T(a int) { *(*int)(unsafe.Pointer(&hold.p)) = a; *hold.p = 7 }\n\nvar hold = new(struct{ p *byte })", true},
		{"func T(a int) { s := struct{ in; p *byte }{}; *(*int)(unsafe.Add(unsafe.Pointer(&s.n), 8)) = a; *s.p = 7 }\n\ntype in struct{ n int }", true},
		{"func T(a int) { var m map[int]int; *(*uintptr)(unsafe.Pointer(&m)) = uintptr(a); m[1] = 1 }", true},
		{"func T(a int) { var f func(); *(*uintptr)(unsafe.Pointer(&f)) = uintptr(a); f() }", true},
		{"func T(a int) { s := \"a\"; (*reflect.StringHeader)(unsafe.Pointer(&s)).Data = uintptr(a); println(s) }", true},
		{"func T(a int32) { s := struct{ x, y int32; p *byte }{}; *(*int64)(unsafe.Pointer(&s.y)) = int64(a); *s.p = 7 }", true},
		{"func T(z *struct{ N int }) { type X struct{ p struct{ N int } }; x := (*X)(unsafe.Pointer(z)); x.p.N = 40 }", false},
		{"func T(p *node) int { return (*other)(unsafe.Pointer(p)).n }\n\ntype node struct { next *node; n int }\n\ntype other struct { next *other; n int }", false},
		{"func T(a [2]uint64) byte { return (*[16]byte)(unsafe.Pointer(&a))[9] }", false},

		// A nil pointer plus a number.
		{"func T(a int) { *(*byte)(unsafe.Add(unsafe.Pointer(nil), a)) = 7 }", true},
		{"func T(a int) { *(*byte)(unsafe.Add(nil, a)) = 7 }", true},
		{"func T(a int) { *(*byte)(unsafe.Add(unsafe.Pointer(uintptr(0)), a)) = 7 }", true},
		{"func T(a int) { p := (*byte)(nil); *(*byte)(unsafe.Add(unsafe.Pointer(p), a)) = 7 }", true},
		{"func T(a int) { var p *byte; *(*byte)(unsafe.Add(unsafe.Pointer(p), a)) = 7 }", true},
		{"func T(a int) { var p unsafe.Pointer; q := unsafe.Add(p, a); poke(q) }\n\nfunc poke(p unsafe.Pointer) {}", true},
		{"func T(a int) { var p *byte; u := uintptr(unsafe.Pointer(p)); *(*byte)(unsafe.Pointer(u + uintptr(a))) = 7 }", true},
		{"func T(a int) { var p *byte; u := uintptr(unsafe.Pointer(p)); u += uintptr(a); *(*byte)(unsafe.Pointer(u)) = 7 }", true},
		{"func T(a int) { p := unsafe.Pointer(nil); for range a { p = unsafe.Add(p, a) }; *(*byte)(p) = 7 }", true},
		{"func T(a int) { sort.Sort(L{a, a}) }\n\ntype L []int\n\nfunc (l L) Len() int { return len(l) }\n\nfunc (l L) Swap(i, j int) {}\n\nfunc (l L) Less(i, j int) bool { *(*byte)(unsafe.Pointer(uintptr(l[0]))) = 7; return false }", true},
		{"func T(a int) { var s sort.Interface = L{a, a}; sort.Sort(s) }\n\ntype L []int\n\nfunc (l L) Len() int { return len(l) }\n\nfunc (l L) Swap(i, j int) {}\n\nfunc (l L) Less(i, j int) bool { *(*byte)(unsafe.Pointer(uintptr(l[0]))) = 7; return false }", true},
		{"func T(a int) { f := sort.Sort; f(L{a, a}) }\n\ntype L []int\n\nfunc (l L) Len() int { return len(l) }\n\nfunc (l L) Swap(i, j int) {}\n\nfunc (l L) Less(i, j int) bool { *(*byte)(unsafe.Pointer(uintptr(l[0]))) = 7; return false }", true},
		{"func T(a int) { defer sort.Sort(L{a, a}) }\n\ntype L []int\n\nfunc (l L) Len() int { return len(l) }\n\nfunc (l L) Swap(i, j int) {}\n\nfunc (l L) Less(i, j int) bool { *(*byte)(unsafe.Pointer(uintptr(l[0]))) = 7; return false }", true},
		{"func T(a int) { reflect.ValueOf(L{a, a}).Method(1).Call(nil) }\n\ntype L []int\n\nfunc (l L) Len() int { return len(l) }\n\nfunc (l L) Swap(i, j int) {}\n\nfunc (l L) Less(i, j int) bool { *(*byte)(unsafe.Pointer(uintptr(l[0]))) = 7; return false }", true},
		{"func T(a int) { put(L{a, a}) }\n\nfunc put(s sort.Interface) { sort.Sort(s) }\n\ntype L []int\n\nfunc (l L) Len() int { return len(l) }\n\nfunc (l L) Swap(i, j int) {}\n\nfunc (l L) Less(i, j int) bool { *(*byte)(unsafe.Pointer(uintptr(l[0]))) = 7; return false }", true},
		{"func T(a int) { put(L{a, a}) }\n\nfunc put[X sort.Interface](s X) { sort.Sort(s) }\n\ntype L []int\n\nfunc (l L) Len() int { return len(l) }\n\nfunc (l L) Swap(i, j int) {}\n\nfunc (l L) Less(i, j int) bool { *(*byte)(unsafe.Pointer(uintptr(l[0]))) = 7; return false }", true},
		{"func T(a uintptr) { log.Print(a) }\n\ntype W struct{ u uintptr }\n\nfunc (w *W) Write(b []byte) (int, error) { *(*byte)(unsafe.Pointer(w.u)) = 7; return 0, nil }\n\nfunc init() { log.SetOutput(&W{}) }", true},
		{"func T(s []int) { sort.Sort(sort.IntSlice(s)) }", false},
		{"func T(a int) int { p := new([8]byte); return int(*(*byte)(unsafe.Add(unsafe.Pointer(p), a))) }", false},
		{"func T(s []byte, i int) { p := unsafe.Pointer(&s[0]); *(*byte)(unsafe.Add(p, i)) = 1 }", false},
		{"func T(a int) { u := uintptr(unsafe.Pointer(nil)); u = u + uintptr(a); *(*byte)(unsafe.Pointer(u)) = 7 }", true},
		{"func T(a int) { u := uintptr(unsafe.Pointer(nil)); func() { u = u + uintptr(a) }(); *(*byte)(unsafe.Pointer(u)) = 7 }", true},
		{"func T(a int) { u := uintptr(unsafe.Pointer(nil)); v := u; for range 1 { v = u + uintptr(a); u = v }; *(*byte)(unsafe.Pointer(u)) = 7 }", true},
		{"func T(a int) { u := uintptr(unsafe.Pointer(nil)); for i := 63; i >= 0; i-- { u = u * 2; if a>>i&1 == 1 { u = u + 1 } }; *(*byte)(unsafe.Pointer(u)) = 7 }", true},
		{"func T(a int) { p := unsafe.Pointer(nil); for range a { p = unsafe.Add(p, 1) }; *(*byte)(p) = 7 }", true},
		{"func T(a int) { (*[1 << 46]byte)(unsafe.Pointer(uintptr(0x400000)))[a-0x400000] = 7 }", true},
		{"func T(a int) { unsafe.Slice((*byte)(unsafe.Pointer(uintptr(0x400000))), 1<<46)[a-0x400000] = 7 }", true},
		{"func T(a int) { (*[1 << 46]byte)(unsafe.Add(nil, 0x400000))[a-0x400000] = 7 }", true},
		{"func T(a int) { var s []byte; *(*byte)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(s)), a)) = 7 }", true},
		{"func T(a int) { *(*byte)(unsafe.Add(unsafe.Pointer(unsafe.SliceData([]byte(nil))), a)) = 7 }", true},
		{"func T(h *H) int { return *(*int)(unsafe.Pointer(h)) }\n\ntype H int\n\nfunc (h H) Hit() { *(*byte)(unsafe.Pointer(uintptr(h))) = 7 }", false},
		{"func T(s []byte) byte { p := unsafe.Pointer(&s[0]); r := byte(0); for range s { r += *(*byte)(p); p = unsafe.Add(p, 1) }; return r }", false},
		{"func T(s []byte) { p := unsafe.Pointer(unsafe.SliceData(s)); *(*byte)(unsafe.Add(p, 1)) = 7 }", false},
		{"func T(a int) { u := uintptr(unsafe.Pointer(nil)); for range a { u++ }; *(*byte)(unsafe.Pointer(u)) = 7 }", true},
		{"func T(a int) { u := uintptr(unsafe.Pointer(nil)); for u < uintptr(a) { u++ }; *(*byte)(unsafe.Pointer(u)) = 7 }", true},
		{"func T(a int) { u := uintptr(unsafe.Pointer(nil)); for range a { func() { u++ }() }; *(*byte)(unsafe.Pointer(u)) = 7 }", true},
		{"func T(a int) { u := uintptr(unsafe.Pointer(nil)); for range -a { u-- }; *(*byte)(unsafe.Pointer(u)) = 7 }", true},
		{"func T(a int) { s := []byte(nil); *(*byte)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(s)), a)) = 7 }", true},
		{"func T(a int) { var s []byte; t := s; *(*byte)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(t)), a)) = 7 }", true},
		{"func T(a int) { var s []byte; *(*byte)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(s[:])), a)) = 7 }", true},
		{"func T(a int) { s := []byte(nil); t := s; s = t; *(*byte)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(t)), a)) = 7 }", true},
		{"func T(s []byte) { u := uintptr(unsafe.Pointer(&s[0])); u++; *(*byte)(unsafe.Pointer(u)) = 7 }", false},
		{"func T(s []byte) { t := s[1:]; p := unsafe.Pointer(unsafe.SliceData(t)); *(*byte)(unsafe.Add(p, 1)) = 7 }", false},

		// A copy of a pointer as a number (issue #1324).
		{"func T(b []*uint64) { bb := *(*[]uint64)(unsafe.Pointer(&b)); bb[0] = bb[1] }", true},
		{"func T(b []*uint64) { bb := unsafe.Slice((*uint64)(unsafe.Pointer(&b[0])), len(b)); bb[0] = bb[1] }", true},
		{"func T(b []*uint64) { bb := unsafe.Slice((*uint64)(unsafe.Pointer(&b[0])), len(b)); copy(bb, bb[1:]) }", true},
		{"func T(b *[2]*uint64) { x := *(*[2]uint64)(unsafe.Pointer(b)); *(*[2]uint64)(unsafe.Pointer(b)) = [2]uint64{x[1], x[1]} }", true},
		{"func T(b []*uint64) { *(*uint64)(unsafe.Pointer(&b[0])) = *(*uint64)(unsafe.Pointer(&b[1])) }", true},

		{"func T(f float64) uint64 { return *(*uint64)(unsafe.Pointer(&f)) }", false},
	} {
		src := "package p\n\nimport (\n\t\"log\"\n\t\"reflect\"\n\t\"sort\"\n\t\"sync/atomic\"\n\t\"unsafe\"\n)\n\nvar _ = reflect.ValueOf\n\nvar _ = sort.Ints\n\nvar _ = log.Print\n\nvar _ atomic.Uintptr\n\nvar _ unsafe.Pointer\n\nvar keep uint64\n\n" +
			"//lean:trusted\n//lean:ensures true\n" + tc.code + "\n\n//lean:ensures true\nfunc Keep() { keep = 1 }\n"
		_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
		if got := err != nil && strings.Contains(err.Error(), "(issue #910)"); got != tc.bad {
			t.Errorf("%s\n\terror = %v, want an error of issue #910: %v", tc.code, err, tc.bad)
		}
	}
}

// TestTrustedForgeDep has a trusted function that calls a function of another package that
// makes a pointer from a number, by its name, as a variable, and as a method of an interface.
func TestTrustedForgeDep(t *testing.T) {
	dir := writeFiles(t, map[string]string{
		"go.mod":   "module m\n\ngo 1.24\n",
		"dep/d.go": "package dep\n\nimport \"unsafe\"\n\nfunc Poke(a uintptr) { poke(a) }\n\nfunc poke(a uintptr) { *(*byte)(unsafe.Pointer(a)) = 7 }\n",
		"dep/v.go": "package dep\n\nvar Var = poke\n\ntype I interface{ Poke(a uintptr) }\n\ntype impl struct{}\n\nfunc (impl) Poke(a uintptr) { poke(a) }\n\nfunc New() I { return impl{} }\n",
		"q/q.go":   "package q\n\nimport \"m/dep\"\n\n//lean:trusted\n//lean:ensures true\nfunc T(a int) { dep.Var(uintptr(a)) }\n",
		"r/r.go":   "package r\n\nimport \"m/dep\"\n\n//lean:trusted\n//lean:ensures true\nfunc T(a int) { dep.New().Poke(uintptr(a)) }\n",
		"dep/s.go": "package dep\n\ntype S interface{ Hit() }\n\nfunc Do(s S) { s.Hit() }\n",
		"s/s.go":   "package s\n\nimport (\n\t\"m/dep\"\n\t\"unsafe\"\n)\n\ntype H int\n\n\nfunc (h H) Hit() { *(*byte)(unsafe.Pointer(uintptr(h))) = 7 }\n\n//lean:trusted\n//lean:ensures true\nfunc T(a int) { dep.Do(H(a)) }\n",
		"u/u.go":   "package u\n\nimport (\n\t\"m/dep\"\n\t\"unsafe\"\n)\n\ntype H int\n\nfunc (h H) Hit() { *(*byte)(unsafe.Pointer(uintptr(h))) = 7 }\n\n//lean:trusted\n//lean:ensures true\nfunc T(a int) { var x dep.S = H(a); dep.Do(x) }\n",
		"p/p.go":   "package p\n\nimport \"m/dep\"\n\n//lean:trusted\n//lean:ensures true\nfunc T(a int) { dep.Poke(uintptr(a)) }\n",
	})
	for _, p := range []string{"p", "q", "r", "s", "u"} {
		_, err := Dir(filepath.Join(dir, p), Options{})
		if err == nil || !strings.Contains(err.Error(), "(unsafe.Pointer of a number at ") {
			t.Errorf("%s: error = %v", p, err)
		}
	}
}

// TestTrustedTextBytes has bodies of trusted functions that get the bytes of a string, which
// can be the memory of a slice, and tells if each can write them (issue #910).
func TestTrustedTextBytes(t *testing.T) {
	const x = "x := *(*string)(unsafe.Pointer(&s)); "
	const helper = "\n\nfunc bytesOf(x string) []byte { return unsafe.Slice(unsafe.StringData(x), len(x)) }"
	const viaVar = "\n\nvar bytesOf = func(x string) []byte { return unsafe.Slice(unsafe.StringData(x), len(x)) }"
	for _, tc := range []struct {
		code string
		bad  bool
	}{
		{"func T(s []byte) { " + x + "*unsafe.StringData(x) = 7 }", true},
		{"func T(s []byte) { " + x + "p := unsafe.StringData(x); *p = 7 }", true},
		{"func T(s []byte) { " + x + "unsafe.Slice(unsafe.StringData(x), 1)[0] = 7 }", true},
		{"func T(s []byte) { " + x + "copy(unsafe.Slice(unsafe.StringData(x), 1), \"a\") }", true},
		{"func T(s []byte) { " + x + "b := unsafe.Slice(unsafe.StringData(x), 1); clear(b) }", true},
		{"func T(s []byte) { " + x + "*(*byte)(unsafe.Pointer(unsafe.StringData(x))) = 7 }", true},
		{"func T(s []byte) { " + x + "(func() { *unsafe.StringData(x) = 7 })() }", true},
		{"func T(s []byte) { " + x + "*(unsafe.StringData)(x) = 7 }", true},
		{"func T(s []byte) { poke(unsafe.String(&s[0], len(s))) }\n\nfunc poke(x string) { *unsafe.StringData(x) = 7 }", true},
		{"func T(s []byte) { poke(unsafe.StringData(unsafe.String(&s[0], len(s)))) }\n\nfunc poke(p *byte) { *p = 7 }", true},
		{"func T(s []byte) { " + x + "bytesOf(x)[0] = 7 }" + helper, true},
		{"func T(s []byte) { " + x + "two(x)[0] = 7 }\n\nfunc two(x string) []byte { return bytesOf(x) }" + helper, true},
		{"func T(s []byte) { " + x + "f := bytesOf; f(x)[0] = 7 }" + helper, true},
		{"func T(s []byte) { " + x + "bytesOf(x)[0] = 7 }" + viaVar, true},
		{"func T(s []byte) { " + x + "var i texter = tx{}; i.text(x)[0] = 7 }\n\ntype texter interface{ text(string) []byte }\n\ntype tx struct{}\n\nfunc (tx) text(x string) []byte { return bytesOf(x) }" + helper, true},
		{"func T(s []byte) { " + x + "(*(*[]byte)(unsafe.Pointer(&[]string{x, x}[0])))[0] = 7 }", true},
		{"func T(s []byte) { " + x + "**(**byte)(unsafe.Pointer(&x)) = 7 }", true},
		{"func T(s []byte) { " + x + "(*(*[]byte)(unsafe.Pointer(&struct{ s string; n int }{x, 1})))[0] = 7 }", true},

		{"func T(s []byte) { " + x + "u := uintptr(unsafe.Pointer(unsafe.StringData(x))); *(*byte)(unsafe.Pointer(u)) = 7 }", true},

		{"func T(s string) uintptr { return uintptr(unsafe.Pointer(unsafe.StringData(s))) }", false},
		{"func T(s string, i int) uint64 { return *(*uint64)(unsafe.Add(unsafe.Pointer(unsafe.StringData(s)), i)) }", false},
		{"func T(s string, i int) uint64 { p := unsafe.Pointer(unsafe.StringData(s)); q := unsafe.Add(p, i); return *(*uint64)(q) }", false},
		{"func T(s []byte, i int) { " + x + "p := unsafe.Pointer(unsafe.StringData(x)); q := unsafe.Add(p, i); *(*uint64)(q) = 7 }", true},
		{"func T(s string) uint64 { h := uint64(0); p := unsafe.Pointer(unsafe.StringData(s)); for range len(s) / 8 { h ^= *(*uint64)(p); p = unsafe.Add(p, 8) }; return h }", false},
		{"func T(s []byte) { " + x + "p := unsafe.Pointer(unsafe.StringData(x)); for range s { *(*byte)(p) = 7; p = unsafe.Add(p, 1) } }", true},
		{"func T(s []byte) { " + x + "p := unsafe.StringData(x); q := &p; **q = 7; p = nil }", true},
		{"func T(s []byte) { " + x + "last = unsafe.Pointer(unsafe.StringData(x)); *(*byte)(last) = 7 }\n\nvar last unsafe.Pointer", true},
		{"func T(s []byte) { " + x + "last = unsafe.StringData(x); poke() }\n\nvar last *byte\n\nfunc poke() { *last = 7 }", true},
		{"func T(s []byte) { " + x + "*give(x) = 7 }\n\nfunc give(x string) (p *byte) { p = unsafe.StringData(x); return }", true},
		{"func T(s string) byte { return *unsafe.StringData(s) }", false},
		{"func T(s string) byte { return unsafe.Slice(unsafe.StringData(s), len(s))[0] }", false},
		{"func T(s string) uint64 { b := unsafe.Slice(unsafe.StringData(s), len(s)); h := uint64(0); for _, c := range b { h = h*31 + uint64(c) }; return h }", false},
		{"func T(s string) uint64 { return hash(unsafe.Slice(unsafe.StringData(s), len(s))) }\n\nfunc hash(b []byte) uint64 { return uint64(b[0]) }", false},
		{"func T(s string) uint64 { return hash(bytesOf(s)) }\n\nfunc hash(b []byte) uint64 { return uint64(b[0]) }" + helper, false},
		{"func T(s string) uint32 { return crc32.ChecksumIEEE(bytesOf(s)) }" + helper, false},
		{"func T(s string) string { return string(unsafe.Slice(unsafe.StringData(s), len(s))) }", false},
	} {
		src := "package p\n\nimport (\n\t\"hash/crc32\"\n\t\"unsafe\"\n)\n\nvar _ = crc32.IEEE\n\n//lean:trusted\n//lean:ensures true\n" + tc.code + "\n"
		_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
		if got := err != nil && strings.Contains(err.Error(), "(issue #910)"); got != tc.bad {
			t.Errorf("%s\n\terror = %v, want an error of issue #910: %v", tc.code, err, tc.bad)
		}
	}
}
