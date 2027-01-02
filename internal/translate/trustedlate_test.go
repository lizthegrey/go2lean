package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestTrustedLateForms has bodies of trusted functions with code that can write a parameter
// after the function returned, in an indirect form, and tells if it is an error (issue #906).
func TestTrustedLateForms(t *testing.T) {
	const inn = "\n\n//lean:trusted\nfunc inn(s []int) { d := make(chan int); go func() { defer close(d); s[0] = 7 }(); if len(s) > 1 { panic(1) }; <-d }"
	const c = "c := make(chan int); go func() { defer close(c); "
	for _, tc := range []struct {
		body string
		bad  bool
	}{
		// A method value.
		{"f := q.Do; go f() }", true},
		{"f := q.Do; time.AfterFunc(1, f) }", true},
		{"f := q.Do; go func() { f() }() }", true},
		{"f := q.Do; defer func() { go f() }() }", true},
		{"var f func(); f = q.Do; g := f; go g() }", true},
		{"f := Doer(q).Do; go f() }", true},
		{"f := sort.IntSlice(s).Swap; go f(0, 1) }", true},
		{"m := map[int]func(){0: q.Do}; go m[0]() }", true},
		{"x := struct{ f func() }{q.Do}; go x.f() }", true},
		{"run(q.Do) }\n\n//lean:trusted\nfunc run(f func()) { go f() }", true},
		{"w := &W{q.Do}; w.Go() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }", true},
		{"w := &W{func() { q.n = 7 }}; w.Go() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }", true},
		{"w := &W{}; w.f = q.Do; w.Go() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }", true},
		{"w := &W{q.Do}; gof(w.f) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gof(f func()) { go f() }", true},
		{"w := &W{q.Do}; late(w.f) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc late(f func()) { time.AfterFunc(1, f) }", true},
		{"gowp(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"gowp(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { gow(w) }\n\n//lean:trusted\nfunc gow(w *W) { go w.f() }", true},
		{"var g goer = &W{q.Do}; g.Go() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }\n\ntype goer interface{ Go() }", true},
		{"w := &W{q.Do}; w.now() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) now() { w.f() }", false},
		{"w := &W{q.Do}; w.f(); other() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc other() { go println(1) }", false},
		{"var e error = &W{q.Do}; start(e) }\n\n//lean:trusted\nfunc start(e error) { e.(*W).Go() }\n\ntype W struct{ f func() }\n\nfunc (w *W) Error() string { return \"\" }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }", true},
		{"var x any = &W{q.Do}; start(x) }\n\n//lean:trusted\nfunc start(x any) { x.(*W).Go() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }", true},
		{"}\n\n//lean:trusted\n//lean:ensures r != nil\nfunc Make() (r *Q) { r = &Q{}; w := &W{r.Do}; w.Go(); return r }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }", true},
		{"w := &W{q.Do}; h := w.Go; h() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"f := gowp; f(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"ps := []func(*W){gowp}; ps[0](&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"w := &W{q.Do}; x := struct{ g func() }{w.Go}; x.g() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"f := (*W).Go; f(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"w := &W{q.Do}; var o sync.Once; o.Do(w.Go) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"gg[*W](&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc gg[T interface{ Go() }](x T) { x.Go() }", true},
		{"sort.Sort(L{q.Do, q.Do}) }\n\ntype L []func()\n\n//lean:trusted\nfunc (l L) Len() int { return 2 }\n\n//lean:trusted\nfunc (l L) Swap(i, j int) {}\n\n//lean:trusted\nfunc (l L) Less(i, j int) bool { go l[0](); return false }", true},
		{"srt(L{q.Do, q.Do}) }\n\ntype L []func()\n\n//lean:trusted\nfunc (l L) Len() int { return 2 }\n\n//lean:trusted\nfunc (l L) Swap(i, j int) {}\n\n//lean:trusted\nfunc (l L) Less(i, j int) bool { go l[0](); return false }\n\n//lean:trusted\nfunc srt(l L) { sort.Sort(l) }", true},
		{"hook(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) Go() { go w.f() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\nvar hook = gowp", true},
		{"w := &W{q.Do}; h := w.now; h() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) now() { w.f() }", false},
		{"sort.Sort(sort.IntSlice(s)); f := q.Do; f() }", false},
		{"hook(&W{q.Do}) }\n\ntype W struct{ f func() }\n\nvar hook = func(w *W) { go w.f() }", true},
		{"hook(&W{q.Do}) }\n\ntype W struct{ f func() }\n\nvar hook = func(w *W) { w.f() }", false},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, r R) { r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\ntype R struct{ run func(*W) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { g := run; g(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { g := gowp; g = run; g(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := R{run}; r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\ntype R struct{ run func(*W) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := &R{}; r.run = run; r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\ntype R struct{ run func(*W) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run []func(*W)) { for _, f := range run { f(&W{q.Do}) } }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { func() { run(&W{q.Do}) }() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := R{now}; r.run = run; r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := R{now}; p := &r.run; *p = run; r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { a := [1]func(*W){now}; for _, a[0] = range []func(*W){run} { }; a[0](&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { a := [1]func(*W){now}; copy(a[:], []func(*W){run}); a[0](&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := &R{now}; p := r; p.run = run; r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := R{now}; r.set(run); r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }\n\nfunc (r *R) set(f func(*W)) { r.run = f }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := R{now}; f := r.set; f(run); r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }\n\nfunc (r *R) set(f func(*W)) { r.run = f }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { m := map[int]func(*W){0: now}; m[0] = run; m[0](&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := R{now}; func() { r.run = run }(); r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := R{now}; r, n := R{run}, 1; _ = n; r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { f := R{run}.Run; f(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }\n\n//lean:may_panic\nfunc (r R) Run(w *W) { r.run(w) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { fs := []func(*W){R{run}.Run}; fs[0](&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }\n\n//lean:may_panic\nfunc (r R) Run(w *W) { r.run(w) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := R{run: now}; r.n = 2; r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W); n int }", false},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := R{now}; r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", false},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := R{now}; p := r; p.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", false},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { f := R{now}.Run; f(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }\n\n//lean:may_panic\nfunc (r R) Run(w *W) { r.run(w) }", false},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := &R{now}; r.run(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", false},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { r := R{now}; if r.run != nil { r.run(&W{q.Do}) } }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }", false},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, r R) { f := r.Run; f(&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }\n\n//lean:may_panic\nfunc (r R) Run(w *W) { r.run(w) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, r R) { use(r.Run, &W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }\n\n//lean:may_panic\nfunc (r R) Run(w *W) { r.run(w) }\n\n//lean:trusted\nfunc use(f func(*W), w *W) { f(w) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, r R) { f := r.Run; func() { f(&W{q.Do}) }() }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc now(w *W) { w.f() }\n\ntype R struct{ run func(*W) }\n\n//lean:may_panic\nfunc (r R) Run(w *W) { r.run(w) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(int)) { f := q.Do; f(); run(2) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc other(n int) { go println(n) }", false},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(int)) { w := &W{q.Do}; w.f(); other(1) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc other(n int) { go println(n) }", false},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(int)) { g := func(w *W) { w.f() }; g(&W{q.Do}); other(1) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc other(n int) { go println(n) }", false},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { call(run, &W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc call(f func(*W), w *W) { f(w) }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc P(q *Q, run func(*W)) { c := struct{ f func(*W); w *W }{run, &W{q.Do}}; callIn(c) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc call(f func(*W), w *W) { f(w) }\n\n//lean:trusted\nfunc callIn(c struct{ f func(*W); w *W }) { c.f(c.w) }", true},
		{"call(gowp, &W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc call(f func(*W), w *W) { f(w) }", true},
		{"call(func(w *W) { w.f() }, &W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }\n\n//lean:trusted\nfunc call(f func(*W), w *W) { f(w) }", false},
		{"h := &http.Server{}; set(&h, &W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc (w *W) ServeHTTP(http.ResponseWriter, *http.Request) { w.f() }\n\n//lean:trusted\nfunc set(h **http.Server, w *W) { (*h).Handler = w }", true},
		{"k := &K{}; k.set(now); now(&W{q.Do}) }\n\ntype W struct{ f func() }\n\ntype K struct{ g func(*W) }\n\nfunc (k *K) set(g func(*W)) { k.g = g }\n\n//lean:trusted\nfunc now(w *W) { w.f() }", false},
		{"}\n\n//lean:trusted\n//lean:requires q != nil && len(fs) > 0\n//lean:ensures q != nil\nfunc P(q *Q, fs []func(*W), n func(int)) { fs[0](&W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc gowp(w *W) { go w.f() }", true},
		{"}\n\n//lean:trusted\n//lean:requires q != nil && len(fs) > 0\n//lean:ensures q != nil\nfunc P(q *Q, fs []func(*W), n func(int)) { two(n, &W{q.Do}) }\n\ntype W struct{ f func() }\n\n//lean:trusted\nfunc other(n int) { go println(n) }\n\n//lean:trusted\nfunc two(n func(int), w *W) { n(1); w.f() }", false},
		{"f := q.Do; f() }", false},
		{"f := q.Do; defer f() }", false},
		{"f := q.Do; f(); go func() { println(1) }() }", false},
		{"f := q.Do; var w sync.WaitGroup; w.Add(1); go func() { defer w.Done(); f() }(); w.Wait() }", false},
		{"each(q.Do) }\n\n//lean:trusted\nfunc each(f func()) { f() }", false},
		// A goroutine that a panic or runtime.Goexit ends before its wait.
		{c + "defer func() { recover() }(); inn(s) }(); <-c }" + inn, true},
		{c + "defer func() { recover() }(); mid(s) }(); <-c }\n\n//lean:trusted\nfunc mid(s []int) { inn(s) }" + inn, true},
		{c + "defer func() { recover() }(); f := inn; f(s) }(); <-c }" + inn, true},
		{c + "inn(s) }(); <-c }\n\n//lean:trusted\nfunc inn(s []int) { d := make(chan int); go func() { defer close(d); s[0] = 7 }(); if len(s) > 1 { runtime.Goexit() }; <-d }", true},
		{"f := inn; " + c + "defer func() { recover() }(); f(s) }(); <-c }" + inn, true},
		{"var i inner = list(s); " + c + "defer func() { recover() }(); i.inn() }(); <-c }\n\ntype inner interface{ inn() }\n\ntype list []int\n\n//lean:trusted\nfunc (l list) inn() { inn(l) }" + inn, true},
		{"var e error = list(s); " + c + "defer func() { recover() }(); _ = e.Error() }(); <-c }\n\ntype list []int\n\n//lean:trusted\nfunc (l list) Error() string { inn(l); return \"\" }" + inn, true},
		{c + "defer func() { recover() }(); sort.Sort(list(s)) }(); <-c }\n\ntype list []int\n\n//lean:trusted\nfunc (l list) Len() int { inn(l); return 0 }\n\n//lean:trusted\nfunc (l list) Less(i, j int) bool { return true }\n\n//lean:trusted\nfunc (l list) Swap(i, j int) {}" + inn, true},
		{c + "defer func() { if r := recover(); r != nil { println(fmt.Sprint(r)) } }(); work(s) }(); <-c }\n\n//lean:trusted\nfunc work(s []int) { s[0] = 7 }", false},
		{"var i sort.Interface = list(s); " + c + "defer func() { recover() }(); sort.Sort(i) }(); <-c }\n\ntype list []int\n\n//lean:trusted\nfunc (l list) Len() int { inn(l); return 0 }\n\n//lean:trusted\nfunc (l list) Less(i, j int) bool { return true }\n\n//lean:trusted\nfunc (l list) Swap(i, j int) {}" + inn, true},
		{c + "defer func() { if r := recover(); r != nil { println(fmt.Sprint(r)) } }(); work(s) }(); <-c }\n\n//lean:trusted\nfunc work(s []int) { s[0] = 7 }\n\ntype list []int\n\n//lean:trusted\nfunc (l list) other() { inn(l) }" + inn, false},
		{c + "inn(s) }(); <-c }" + inn, false},
		{c + "defer func() { recover() }(); work(s) }(); <-c }\n\n//lean:trusted\nfunc work(s []int) { s[0] = 7 }", false},
		// A function of the library that runs code later.
		{"var h http.Server; h.RegisterOnShutdown(q.Do) }", true},
		{"c := exec.Command(\"echo\"); c.Stdout = q; c.Start() }", true},
	} {
		src := "package p\n\nimport (\n\t\"fmt\"\n\t\"net/http\"\n\t\"os/exec\"\n\t\"runtime\"\n\t\"sort\"\n\t\"sync\"\n\t\"time\"\n)\n\n" +
			"var (\n\t_ = fmt.Sprint\n\t_ http.Server\n\t_ exec.Cmd\n\t_ = runtime.GC\n\t_ = sort.Ints\n\t_ sync.Mutex\n\t_ time.Time\n)\n\n" +
			"type Q struct{ n int }\n\nfunc (q *Q) Do() { q.n = 7 }\n\nfunc (q *Q) Write(b []byte) (int, error) { q.n = 7; return len(b), nil }\n\ntype Doer interface{ Do() }\n\n" +
			"//lean:trusted\n//lean:requires q != nil && len(s) > 0\n//lean:ensures q != nil\nfunc F(q *Q, s []int) { " + tc.body + "\n"
		_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
		if got := err != nil && strings.Contains(err.Error(), "(issue #906)"); got != tc.bad {
			t.Errorf("%s\n\terror = %v, want an error of issue #906: %v", tc.body, err, tc.bad)
		}
	}
}

// TestTrustedLateDep has a trusted function that gives a function in a struct to another
// package, which calls it in a goroutine or before it returns (issue #906).
func TestTrustedLateDep(t *testing.T) {
	const p = "\n\nimport \"m/dep\"\n\ntype Q struct{ n int }\n\nfunc (q *Q) Do() { q.n = 7 }\n\n//lean:trusted\n//lean:requires q != nil\n//lean:ensures q != nil\nfunc F(q *Q) { w := &dep.W{F: q.Do}; w."
	dir := writeFiles(t, map[string]string{
		"go.mod":   "module m\n\ngo 1.24\n",
		"dep/d.go": "package dep\n\ntype W struct{ F func() }\n\nfunc (w *W) Go() { start(w) }\n\nfunc start(w *W) { go w.F() }\n\nfunc (w *W) Now() { w.F() }\n",
		"p/p.go":   "package p" + p + "Go() }\n",
		"q/q.go":   "package q" + p + "Now() }\n",
	})
	if _, err := Dir(filepath.Join(dir, "p"), Options{}); err == nil || !strings.Contains(err.Error(), "(issue #906)") {
		t.Errorf("Go: error = %v", err)
	}
	if _, err := Dir(filepath.Join(dir, "q"), Options{}); err != nil && strings.Contains(err.Error(), "(issue #906)") {
		t.Errorf("Now: error = %v", err)
	}
}

// TestTrustedLateRequest has trusted functions that send an HTTP request with a body that net/http can
// read after they returned (issue #1544), and some with a body of their own.
func TestTrustedLateRequest(t *testing.T) {
	const pre = "package p\n\nimport (\n\t\"bytes\"\n\t\"context\"\n\t\"io\"\n\t\"net/http\"\n\t\"net/http/httputil\"\n\t\"net/http/httptest\"\n\tneturl \"net/url\"\n\t\"strings\"\n)\n\nvar (\n\t_ = bytes.NewReader\n\t_ = context.Background\n\t_ io.Reader\n\t_ = http.Get\n\t_ = httptest.NewRecorder\n\t_ = httputil.NewSingleHostReverseProxy\n\t_ neturl.Values\n\t_ = strings.NewReader\n)\n\n"
	const w = "type W struct{ n int }\n\nfunc (w *W) Read(b []byte) (int, error) { w.n++; return len(b), nil }\n\n//lean:trusted\n//lean:requires w != nil\n//lean:ensures w != nil\nfunc Send(w *W, url string) { "
	const b = "//lean:trusted\n//lean:ensures true\nfunc Send(b []byte, url string) { "
	const st = "var n int\n\nfunc Get() int { return n }\n\nfunc Inc() { n++ }\n\ntype W struct{ k int }\n\nfunc (w *W) Read(b []byte) (int, error) { n++; return len(b), nil }\n\n//lean:trusted\n//lean:ensures true\nfunc Send(url string) { "
	for _, c := range []struct {
		code string
		bad  bool
	}{
		{w + "http.Post(url, \"\", w) }", true},
		{w + "t, _ := neturl.Parse(url); var h http.Handler = httputil.NewSingleHostReverseProxy(t); r, _ := http.NewRequest(\"POST\", \"/\", nil); r.Body = io.NopCloser(w); h.ServeHTTP(nil, r) }", true},
		{w + "t, _ := neturl.Parse(url); m := http.NewServeMux(); m.Handle(\"/\", httputil.NewSingleHostReverseProxy(t)); m.ServeHTTP(nil, httptest.NewRequest(\"POST\", \"/\", io.NopCloser(w))) }", true},
		{w + "http.DefaultClient.Post(url, \"\", w) }", true},
		{w + "c := &http.Client{}; c.Post(url, \"\", w) }", true},
		{w + "r, _ := http.NewRequest(\"POST\", url, w); http.DefaultClient.Do(r) }", true},
		{w + "r, _ := http.NewRequestWithContext(context.Background(), \"POST\", url, w); http.DefaultClient.Do(r) }", true},
		{w + "r, _ := http.NewRequest(\"POST\", url, w); http.DefaultTransport.RoundTrip(r) }", true},
		{w + "r, _ := http.NewRequest(\"POST\", url, w); t := &http.Transport{}; t.RoundTrip(r) }", true},
		{w + "r, _ := http.NewRequest(\"POST\", url, nil); r.Body = io.NopCloser(w); http.DefaultClient.Do(r) }", true},
		{w + "r := &http.Request{Body: io.NopCloser(w)}; http.DefaultClient.Do(r) }", true},
		{w + "http.Post(url, \"\", io.LimitReader(w, 3)) }", true},
		{w + "http.Post(url, \"\", io.MultiReader(strings.NewReader(\"a\"), w)) }", true},
		{w + "send(url, w) }\n\n//lean:trusted\nfunc send(url string, r io.Reader) { http.Post(url, \"\", r) }", true},
		{w + "f := http.Post; f(url, \"\", w) }", true},
		{w + "h := func(url string, r io.Reader) { http.Post(url, \"\", r) }; h(url, w) }", true},
		{w + "io.Copy(io.Discard, w) }", false},
		{st + "http.Post(url, \"\", &W{}) }", true},
		{st + "r, _ := http.NewRequest(\"POST\", url, &W{}); http.DefaultClient.Do(r) }", true},
		{b + "http.Post(url, \"\", bytes.NewReader(b)) }", false},
		{b + "http.Post(url, \"\", bytes.NewBuffer(append([]byte(nil), b...))) }", false},
		{b + "r, _ := http.NewRequest(\"POST\", url, bytes.NewReader(b)); r.Header.Set(\"a\", \"b\"); http.DefaultClient.Do(r) }", false},
		{b + "c := &http.Client{}; r, _ := http.NewRequestWithContext(context.Background(), \"POST\", url, bytes.NewReader(b)); resp, err := c.Do(r); if err != nil { return }; defer resp.Body.Close(); io.ReadAll(resp.Body) }", false},
		{b + "http.Post(url, \"\", strings.NewReader(string(b))) }", false},
		{b + "http.Get(url) }", false},
		{b + "http.PostForm(url, nil) }", false},
		{"//lean:trusted\n//lean:requires b != nil\n//lean:ensures b != nil\nfunc Send(b *bytes.Buffer, url string) { http.Post(url, \"\", b) }", true},
		{"//lean:trusted\n//lean:ensures true\nfunc Send(url string) (r []byte) { resp, err := http.Get(url); if err != nil { return nil }; defer resp.Body.Close(); r, _ = io.ReadAll(resp.Body); return r }", false},
		{"//lean:trusted\n//lean:ensures true\nfunc Send(url string) (r []byte) { var buf bytes.Buffer; buf.WriteString(\"a\"); resp, err := http.Post(url, \"\", &buf); if err != nil { return nil }; defer resp.Body.Close(); r, _ = io.ReadAll(resp.Body); return r }", false},
		{"type C struct{ url string; n int }\n\n//lean:trusted\n//lean:requires c != nil\n//lean:ensures c != nil\nfunc Send(c *C, b []byte) { http.Post(c.url, \"\", bytes.NewReader(b)); c.n++ }", false},
		{w + "start(w) }\n\n//lean:trusted\nfunc start(r io.Reader) { go r.Read(nil) }", true},
		{w + "start(w) }\n\nfunc start(r io.Reader) { go func() { io.ReadAll(r) }() }", true},
		{w + "start(url, w) }\n\nfunc start(url string, r io.Reader) { http.Post(url, \"\", r) }", true},
		{w + "r, _ := http.NewRequest(\"POST\", url, w); do(r) }\n\nfunc do(r *http.Request) { http.DefaultClient.Do(r) }", true},
		{w + "f := (http.Post); f(url, \"\", w) }", true},
		{w + "f := http.DefaultClient.Do; r, _ := http.NewRequest(\"POST\", url, w); f(r) }", true},
		{w + "n := w.n; http.Post(url, \"\", strings.NewReader(\"a\")); println(n) }", false},
		{b + "post(url, bytes.NewReader(b)) }\n\n//lean:trusted\nfunc post(url string, r io.Reader) { http.Post(url, \"\", r) }", false},
		{w + "post2(url, w) }\n\n//lean:trusted\nfunc post2(url string, r io.Reader) { post(url, r) }\n\n//lean:trusted\nfunc post(url string, r io.Reader) { http.Post(url, \"\", r) }", true},
		{w + "r := &http.Request{Body: io.NopCloser(w)}; do(r) }\n\nfunc do(r *http.Request) { http.DefaultClient.Do(r) }", true},
		{"//lean:trusted\n//lean:requires b != nil\n//lean:ensures b != nil\nfunc Send(b *bytes.Buffer) { r := &http.Request{Body: io.NopCloser(b)}; do(r) }\n\nfunc do(r *http.Request) { http.DefaultClient.Do(r) }", true},
		{st + "post(url, &W{}) }\n\n//lean:trusted\nfunc post(url string, r io.Reader) { http.Post(url, \"\", r) }", true},
	} {
		_, err := Sources(map[string][]byte{"p.go": []byte(pre + c.code + "\n")}, Options{})
		late := err != nil && strings.Contains(err.Error(), "(issue #906)")
		if late != c.bad || !c.bad && err != nil {
			t.Errorf("%s\n\terror = %v, want an error of issue #906: %v", c.code, err, c.bad)
		}
	}
}

// TestTrustedLateRequestDep sends the request in another package.
func TestTrustedLateRequestDep(t *testing.T) {
	const do = "package dep\n\nimport (\n\t\"bytes\"\n\t\"io\"\n\t\"net/http\"\n)\n\nfunc Do(r *http.Request) { http.DefaultClient.Do(r) }\n\nfunc Post(url string, r io.Reader) { http.Post(url, \"\", r) }\n\nfunc Start(r io.Reader) { go r.Read(nil) }\n\nfunc Read(r io.Reader) { r.Read(nil) }\n\ntype Rd struct{ P *int }\n\nfunc (r Rd) Read(b []byte) (int, error) { *r.P = 7; return 0, io.EOF }\n\nfunc (r Rd) Close() error { return nil }\n\nfunc Mk(u string, p *int) *http.Request { r, _ := http.NewRequest(\"POST\", u, nil); r.Body = Rd{p}; return r }\n\nfunc MkLit(u string, p *int) *http.Request { return &http.Request{Body: Rd{p}} }\n\ntype Cl struct{ io.Reader; P *int }\n\nfunc (r Cl) Close() error { *r.P = 7; return nil }\n\ntype S struct{ r io.Reader; R io.Reader }\n\nfunc New(r io.Reader) *S { return &S{r: r} }\n\nfunc (s *S) St(u string) { http.Post(u, \"\", s.r) }\n\nfunc StS(s S) { go s.R.Read(nil) }\n\nfunc StV(r ...io.Reader) { go r[0].Read(nil) }\n\ntype R interface{ Read([]byte) (int, error) }\n\nfunc StR(r R) { go r.Read(nil) }\n\nfunc NewReq(u string, b []byte) *http.Request { r, _ := http.NewRequest(\"POST\", u, bytes.NewReader(b)); return r }\n\nfunc NewReqR(u string, b io.Reader) *http.Request { r, _ := http.NewRequest(\"POST\", u, b); return r }\n"
	const reader = "type W struct{ n int }\n\nfunc (w *W) Read(b []byte) (int, error) { w.n++; return len(b), nil }\n\n"
	const send = "//lean:trusted\n//lean:requires w != nil\n//lean:ensures w != nil\nfunc Send(w *W, url string) { "
	for _, tc := range []struct {
		code string
		bad  bool
	}{
		{reader + send + "r, _ := http.NewRequest(\"POST\", url, w); dep.Do(r) }", true},
		{reader + send + "dep.Post(url, w) }", true},
		{reader + send + "dep.Start(w) }", true},
		{reader + send + "dep.Read(w) }", false},
		{reader + send + "dep.New(w).St(url) }", true},
		{reader + send + "dep.StS(dep.S{R: w}) }", true},
		{reader + send + "dep.StV(w) }", true},
		{reader + send + "dep.StV(bytes.NewReader(nil), w) }", true},
		{reader + send + "dep.StR(w) }", true},
		{reader + send + "s := dep.New(w); s.St(url) }", true},
		{reader + send + "st(w) }\n\n//lean:trusted\nfunc st(r *W) { dep.StV(r) }", true},
		{reader + send + "sts([]io.Reader{w}) }\n\n//lean:trusted\nfunc sts(r []io.Reader) { go r[0].Read(nil) }", true},
		{reader + send + "stm(map[int]io.Reader{0: w}) }\n\n//lean:trusted\nfunc stm(r map[int]io.Reader) { go r[0].Read(nil) }", true},
		{reader + send + "var r io.Reader = w; stp(&r) }\n\n//lean:trusted\nfunc stp(r *io.Reader) { go (*r).Read(nil) }", true},
		{reader + send + "dep.New(w) }", false},
		{"type W struct{ n int }\n\n" + send + "http.DefaultClient.Do(dep.Mk(url, &w.n)) }", true},
		{"type W struct{ n int }\n\n" + send + "http.DefaultClient.Do(dep.MkLit(url, &w.n)) }", true},
		{"type W struct{ n int }\n\n" + send + "http.Post(url, \"\", dep.Cl{Reader: bytes.NewReader(nil), P: &w.n}) }", true},
		{"type W struct{ n int }\n\n" + send + "http.DefaultClient.Do(&http.Request{Body: dep.Cl{P: &w.n}}) }", true},
		{"//lean:trusted\n//lean:ensures true\nfunc Send(b []byte, url string) { http.DefaultClient.Do(dep.NewReq(url, b)) }", false},
		{"//lean:trusted\n//lean:ensures true\nfunc Send(b []byte, url string) { http.DefaultClient.Do(dep.NewReqR(url, bytes.NewReader(b))) }", false},
		{"//lean:trusted\n//lean:ensures true\nfunc Send(b []byte, url string) { r := dep.NewReqR(url, bytes.NewReader(b)); r.Header.Set(\"a\", \"b\"); dep.Do(r) }", false},
		{"//lean:trusted\n//lean:ensures true\nfunc Send(b []byte, url string) { dep.New(bytes.NewReader(b)).St(url) }", false},
		{send + "r, _ := http.NewRequest(\"POST\", url, bytes.NewReader(nil)); dep.Do(r); w.n++ }\n\ntype W struct{ n int }", false},
		{"//lean:trusted\n//lean:ensures true\nfunc Send(b []byte, url string) { r, _ := http.NewRequest(\"POST\", url, bytes.NewReader(b)); dep.Do(r) }", false},
		{"//lean:trusted\n//lean:ensures true\nfunc Send(b []byte, url string) { dep.Post(url, bytes.NewReader(b)) }", false},
	} {
		dir := writeFiles(t, map[string]string{"go.mod": "module m\n\ngo 1.24\n", "dep/d.go": do,
			"p/p.go": "package p\n\nimport (\n\t\"bytes\"\n\t\"io\"\n\t\"net/http\"\n\n\t\"m/dep\"\n)\n\nvar (\n\t_ = bytes.NewReader\n\t_ = http.Get\n\t_ = dep.Do\n\t_ io.Reader\n)\n\n" + tc.code + "\n"})
		_, err := Dir(filepath.Join(dir, "p"), Options{})
		if late := err != nil && strings.Contains(err.Error(), "(issue #906)"); late != tc.bad || !tc.bad && err != nil {
			t.Errorf("%s\n\terror = %v, want an error of issue #906: %v", tc.code, err, tc.bad)
		}
	}
}
