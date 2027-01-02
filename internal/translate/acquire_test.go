package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestAcquires has functions that acquire a mutex, an atomic or a channel, and callers that
// can reach shared memory, and tells if the call is an error (issues #1183 and #1556).
func TestAcquires(t *testing.T) {
	const same = "\n\n//lean:requires g != nil\nfunc Same(g *G) bool { x := g.N; h(); return x == g.N }"
	const trusted = "//lean:trusted\n//lean:ensures true\n"
	const global = "var mu sync.Mutex\n\n"
	for _, tc := range []struct {
		code string
		bad  bool
	}{
		// With no trusted function.
		{global + "func h() { mu.Unlock(); mu.Lock() }" + same, true},
		{global + "func h() { h2() }\n\nfunc h2() { mu.Unlock(); mu.Lock() }" + same, true},
		{global + "func h() { mu.Lock(); mu.Unlock() }\n\nfunc ap(f func()) { f() }\n\nfunc Same(g *G) bool { x := g.N; ap(h); return x == g.N }", true},
		{global + "type I interface{ h() }\n\ntype M struct{}\n\nfunc (M) h() { mu.Lock(); mu.Unlock() }\n\n//lean:requires i != nil\nfunc Same(i I, g *G) bool { x := g.N; i.h(); return x == g.N }", true},
		{global + "type L []int\n\nfunc (l L) Len() int { return len(l) }\n\nfunc (l L) Swap(i, j int) {}\n\nfunc (l L) Less(i, j int) bool { mu.Lock(); mu.Unlock(); return false }\n\nfunc Same(g *G) bool { x := g.N; sort.Sort(L{1, 2}); return x == g.N }", true},
		{"type L struct{ mu *sync.Mutex }\n\nfunc (l L) h() { l.mu.Unlock(); l.mu.Lock() }\n\nfunc Same(l L, g *G) bool { x := g.N; l.h(); return x == g.N }", true},
		{global + "func h() { mu.Lock(); mu.Unlock() }\n\nfunc Same() { h() }", false},
		{global + "func h() { mu.Lock(); mu.Unlock() }\n\nfunc Same(n int, s string) { h() }", false},
		{"func h() { var m sync.Mutex; m.Lock(); m.Unlock() }" + same, false},
		{"type S struct {\n\tmu sync.Mutex\n\tn  int\n}\n\n//lean:requires s != nil\nfunc (s *S) h() { s.mu.Lock(); s.n++; s.mu.Unlock() }\n\n//lean:requires s != nil\nfunc Same(s *S) { s.h() }", false},

		// In a trusted function.
		{trusted + "func hh(m *sync.Mutex) { m.Unlock(); m.Lock() }\n\n//lean:requires m != nil\nfunc Same(m *sync.Mutex, g *G) bool { x := g.N; hh(m); return x == g.N }", true},
		{trusted + "func hh(m *atomic.Int32) { for m.Load() == 0 { } }\n\n//lean:requires m != nil\nfunc Same(m *atomic.Int32, g *G) bool { x := g.N; hh(m); return x == g.N }", true},
		{trusted + "func hh(m *atomic.Int32) { f := m.Load; for f() == 0 { } }\n\n//lean:requires m != nil\nfunc Same(m *atomic.Int32, g *G) bool { x := g.N; hh(m); return x == g.N }", true},
		{trusted + "func hh(m *sync.RWMutex) { m.RLocker().Lock() }\n\n//lean:requires m != nil\nfunc Same(m *sync.RWMutex, g *G) bool { x := g.N; hh(m); return x == g.N }", true},
		{trusted + "func hh(m *sync.Mutex) { (*sync.Mutex).Lock(m) }\n\n//lean:requires m != nil\nfunc Same(m *sync.Mutex, g *G) bool { x := g.N; hh(m); return x == g.N }", true},
		{trusted + "func hh(s *S) { f := s.mu.Lock; f() }\n\ntype S struct {\n\tmu sync.Mutex\n\tn  int\n}\n\n//lean:requires s != nil\nfunc Same(s *S) bool { x := s.n; hh(s); return x == s.n }", true},
		{trusted + "func h() { c := make(chan int); go func() { defer close(c) }(); <-c }" + same, false},
		{trusted + "func h() { var w sync.WaitGroup; w.Add(1); go func() { defer w.Done() }(); w.Wait() }" + same, false},
		{trusted + "func h() { var m sync.Map; m.Store(1, 2); f := m.Load; f(1) }" + same, false},
		{trusted + "func hh(p *sync.Mutex) { m := p; m.Unlock(); m.Lock() }\n\n//lean:requires p != nil\nfunc Same(p *sync.Mutex, g *G) bool { x := g.N; hh(p); return x == g.N }", true},
		{trusted + "func hh(p *sync.Mutex) { var m sync.Locker = p; m.Unlock(); m.Lock() }\n\n//lean:requires p != nil\nfunc Same(p *sync.Mutex, g *G) bool { x := g.N; hh(p); return x == g.N }", true},
		{trusted + "func h() { s := &S{}; s.mu.Lock(); s.mu.Unlock() }\n\ntype S struct {\n\tmu sync.Mutex\n\tn  int\n}" + same, false},
		{trusted + "func h() { m := &sync.Mutex{}; m.Lock(); m.Unlock() }" + same, false},
		{trusted + "func h() { time.Sleep(1); <-time.After(1); t := time.NewTimer(1); <-t.C }" + same, false},
	} {
		src := "package p\n\n"
		for _, path := range []string{"sort", "sync", "sync/atomic", "time"} {
			if strings.Contains(tc.code, path[strings.LastIndex(path, "/")+1:]+".") {
				src += "import \"" + path + "\"\n\n"
			}
		}
		src += "type G struct{ N int }\n\n" + tc.code + "\n"
		_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
		if got := err != nil && strings.Contains(err.Error(), "(issue #1556)"); got != tc.bad || !tc.bad && err != nil {
			t.Errorf("%s\n\terror = %v, want an error of issue #1556: %v", tc.code, err, tc.bad)
		}
	}
}

// TestAcquiresDep has a trusted function that waits on a channel of another package, as in
// issue #1183.
func TestAcquiresDep(t *testing.T) {
	dir := writeFiles(t, map[string]string{
		"go.mod":   "module m\n\ngo 1.24\n",
		"sig/s.go": "package sig\n\nimport (\n\t\"sync\"\n\t\"time\"\n)\n\nvar tick = time.NewTicker(1)\n\nvar req, done = make(chan int), make(chan int)\n\nfunc Step() { req <- 1; <-done }\n\nvar mu sync.Mutex\n\nvar w sync.WaitGroup\n\nfunc Wait() { w.Wait() }\n\nvar emb struct{ sync.Mutex }\n\nfunc Embedded() { emb.Unlock(); emb.Lock() }\n\nvar cond = sync.NewCond(&mu)\n\nfunc CondL() { cond.L.Unlock(); cond.L.Lock() }\n\nfunc Value() { f, g := mu.Unlock, mu.Lock; f(); g() }\n\nfunc None() int { <-tick.C; return cap(own()) }\n\nfunc own() chan int { return make(chan int) }\n",
		"p/p.go":   "package p\n\nimport \"m/sig\"\n\ntype G struct{ N int }\n\n//lean:trusted\n//lean:ensures true\nfunc wait() { sig.Step() }\n\n//lean:requires g != nil\nfunc Same(g *G) bool { x := g.N; wait(); return x == g.N }\n",
		"r/r.go":   "package r\n\nimport \"m/sig\"\n\ntype G struct{ N int }\n\n//lean:trusted\n//lean:ensures true\nfunc wait() { sig.Value() }\n\n//lean:requires g != nil\nfunc Same(g *G) bool { x := g.N; wait(); return x == g.N }\n",
		"w/w.go":   "package w\n\nimport \"m/sig\"\n\ntype G struct{ N int }\n\n//lean:trusted\n//lean:ensures true\nfunc wait() { sig.Wait() }\n\n//lean:requires g != nil\nfunc Same(g *G) bool { x := g.N; wait(); return x == g.N }\n",
		"e/e.go":   "package e\n\nimport \"m/sig\"\n\ntype G struct{ N int }\n\n//lean:trusted\n//lean:ensures true\nfunc wait() { sig.Embedded() }\n\n//lean:requires g != nil\nfunc Same(g *G) bool { x := g.N; wait(); return x == g.N }\n",
		"l/l.go":   "package l\n\nimport \"m/sig\"\n\ntype G struct{ N int }\n\n//lean:trusted\n//lean:ensures true\nfunc wait() { sig.CondL() }\n\n//lean:requires g != nil\nfunc Same(g *G) bool { x := g.N; wait(); return x == g.N }\n",
		"q/q.go":   "package q\n\nimport \"m/sig\"\n\ntype G struct{ N int }\n\n//lean:trusted\n//lean:ensures true\nfunc wait() { sig.None() }\n\n//lean:requires g != nil\nfunc Same(g *G) bool { x := g.N; wait(); return x == g.N }\n",
	})
	for _, p := range []string{"p", "r", "w", "e", "l"} {
		if _, err := Dir(filepath.Join(dir, p), Options{}); err == nil || !strings.Contains(err.Error(), "a use of the function wait, which can acquire") {
			t.Errorf("%s: error = %v", p, err)
		}
	}
	if _, err := Dir(filepath.Join(dir, "q"), Options{}); err != nil {
		t.Errorf("None: error = %v", err)
	}
}

// TestAcquiresStruct checks that a trusted function that locks the mutex of a struct gives the
// caller a new struct (issue #1183).
func TestAcquiresStruct(t *testing.T) {
	for _, body := range []string{"s.mu.Unlock(); s.mu.Lock()", "k(s)", "s.rw.RUnlock(); s.rw.RLock()", "atomic.LoadInt32(&s.i)", "s.o.Do(func() {})", "s.a.Load()"} {
		src := "package p\n\nimport (\n\t\"sync\"\n\t\"sync/atomic\"\n)\n\ntype S struct {\n\tmu sync.Mutex\n\trw sync.RWMutex\n\to  sync.Once\n\ti  int32\n\ta  atomic.Int32\n\tn  int\n}\n\n//lean:trusted\n//lean:requires s != nil\n//lean:ensures true\nfunc hh(s *S) { " + body +
			" }\n\n//lean:trusted\nfunc k(s *S) { s.mu.Unlock(); s.mu.Lock() }\n\n//lean:requires s != nil\nfunc Same(s *S) bool { x := s.n; hh(s); return x == s.n }\n"
		r, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
		if err != nil || !strings.Contains(r.Gen, "opaque hh (s : (Option S)) : GoIO (Option S)") {
			t.Errorf("%s: the model does not give s back (error %v)\n%s", body, err, r.Gen)
		}
	}
}

// TestAcquiresPackage has functions of another package that wait for something that comes from a
// package-level variable, in the forms that go2lean did not see at first (issue #1183), and some that
// do not wait. A trusted function calls each one.
func TestAcquiresPackage(t *testing.T) {
	const same = "\n\n//lean:requires g != nil\nfunc Same(g *G) bool { x := g.N; h(); return x == g.N }"
	const tr = "//lean:trusted\n//lean:ensures true\n"
	for _, c := range []struct {
		code string
		bad  bool
	}{
		{"var cs = []chan int{make(chan int)}\n\n" + tr + "func h() { <-cs[0] }", true},
		{"var cs = []chan int{make(chan int)}\n\n" + tr + "func h() { for _, c := range cs { <-c } }", true},
		{"var cs = map[int]chan int{}\n\n" + tr + "func h() { c, _ := cs[1]; <-c }", true},
		{"var cs = map[int]chan int{}\n\n" + tr + "func h() { if c, ok := cs[1]; ok { <-c } }", true},
		{"var x any = make(chan int)\n\n" + tr + "func h() { c := x.(chan int); <-c }", true},
		{"var x any = make(chan int)\n\n" + tr + "func h() { switch c := x.(type) { case chan int: <-c } }", true},
		{"var cc = make(chan chan int)\n\n" + tr + "func h() { c := <-cc; <-c }", true},
		{"type W struct{ c chan int }\n\nvar w W\n\n" + tr + "func h() { v := w; <-v.c }", true},
		{"type W struct{ c chan int }\n\nvar ws []W\n\n" + tr + "func h() { for _, v := range ws { <-v.c } }", true},
		{"var f = func() {}\n\n" + tr + "func h() { f() }", true},
		{"var f = func() {}\n\n" + tr + "func h() { g := f; g() }", true},
		{"var Now = time.Now\n\n" + tr + "func h() { Now() }", true},
		{"var now = time.Now\n\nfunc Set(f func() time.Time) { now = f }\n\n" + tr + "func h() { now() }", true},
		{"var now = time.Now\n\nfunc Set() *func() time.Time { return &now }\n\n" + tr + "func h() { now() }", true},
		{"var n int32\n\nvar load = atomic.LoadInt32\n\n" + tr + "func h() { load(&n) }", true},
		{"var f http.HandlerFunc\n\n" + tr + "func h() { f(nil, nil) }", true},
		{"type S struct{ mu sync.Mutex }\n\nvar w weak.Pointer[S]\n\n" + tr + "func h() { s := w.Value(); k(s) }\n\nfunc k(s *S) { s.mu.Lock() }", true},
		{"var w weak.Pointer[func()]\n\n" + tr + "func h() { v := w; (*v.Value())() }", true},
		{"var cs = map[chan int]int{}\n\n" + tr + "func h() { for c := range cs { <-c } }", true},
		{"var cs = map[int]chan int{}\n\n" + tr + "func h() { for _, c := range cs { <-c } }", true},
		{"type B struct{ mu sync.Mutex }\n\nfunc (b *B) Write(p []byte) (int, error) { b.mu.Lock(); b.mu.Unlock(); return 0, nil }\n\nvar out io.Writer = &B{}\n\n" + tr + "func h() { out.Write(nil) }", true},
		{"type B struct{ mu sync.Mutex }\n\nfunc (b *B) Error() string { b.mu.Lock(); b.mu.Unlock(); return \"\" }\n\nvar err error = &B{}\n\n" + tr + "func h() { err.Error() }", true},
		{"var l = list.New()\n\n" + tr + "func h() { <-l.Front().Value.(chan int) }", true},
		{"var r, w = io.Pipe()\n\nfunc k(r io.Reader) { r.Read(nil) }\n\n" + tr + "func h() { k(r) }", true},
		{"var r, w = io.Pipe()\n\n" + tr + "func h() { r.Read(nil) }", true},
		{"type S struct{ sync.Mutex }\n\ntype L interface{ Lock(); Name() string }\n\nfunc (*S) Name() string { return \"\" }\n\nvar l L = &S{}\n\nfunc k(l L) { l.Lock() }\n\n" + tr + "func h() { k(l) }", true},
		{"type W struct{ f func() }\n\nvar w = &W{}\n\n" + tr + "func h() { w.f() }", true},
		{"var fs = []func(){}\n\n" + tr + "func h() { for _, f := range fs { f() } }", true},
		{"func run(f func()) { f() }\n\nvar f = func() {}\n\n" + tr + "func h() { run(f) }", true},
		{"type W struct{ f func() }\n\nvar w = &W{}\n\nfunc run(w *W) { w.f() }\n\n" + tr + "func h() { run(w) }", true},
		{"type W struct{ f func() }\n\nvar w = &W{}\n\nfunc get() func() { return w.f }\n\n" + tr + "func h() { get()() }", true},
		{"type L interface{ Lock(); Unlock() }\n\ntype E struct{ sync.Mutex }\n\nvar l L = &E{}\n\n" + tr + "func h() { l.Unlock(); l.Lock() }", true},
		{"type E struct{ mu sync.Mutex }\n\nvar e = &E{}\n\n" + tr + "func h() { s := e; s.mu.Unlock(); s.mu.Lock() }", true},
		{"type E struct{ mu sync.Mutex }\n\nvar e = &E{}\n\nfunc (s *E) k() { s.mu.Unlock(); s.mu.Lock() }\n\n" + tr + "func h() { e.k() }", true},
		{"type E struct{ mu sync.Mutex }\n\nvar e = &E{}\n\nfunc k(s *E) { s.mu.Unlock(); s.mu.Lock() }\n\n" + tr + "func h() { s := e; k(s) }", true},
		{"type E struct{ mu sync.Mutex }\n\nvar e = &E{}\n\nfunc get() *E { return e }\n\n" + tr + "func h() { s := get(); s.mu.Unlock(); s.mu.Lock() }", true},
		{"type E struct{ mu sync.Mutex }\n\nvar e = []*E{}\n\nfunc k(s *E) { s.mu.Unlock(); s.mu.Lock() }\n\n" + tr + "func h() { for _, s := range e { k(s) } }", true},
		{"var o = sync.OnceFunc(func() {})\n\n" + tr + "func h() { o() }", true},
		{"var p sync.Pool\n\n" + tr + "func h() { p.Put(1); p.Get() }", true},
		{"var ctx context.Context\n\n" + tr + "func h() { for ctx.Err() == nil { } }", true},
		{"var ctx context.Context\n\n" + tr + "func h() { for context.Cause(ctx) == nil { } }", true},
		{"var r, w = io.Pipe()\n\n" + tr + "func h() { w.Write(nil); r.Read(nil) }", true},
		{"var wg *sync.WaitGroup\n\nfunc k(w *sync.WaitGroup) { w.Wait() }\n\n" + tr + "func h() { k(wg) }", true},
		{"var c = make(chan int)\n\nfunc k(c chan int) { <-c }\n\n" + tr + "func h() { k(c) }", true},
		{"type T struct{ c chan int }\n\nvar v T\n\nfunc k(c T) { <-c.c }\n\n" + tr + "func h() { k(v) }", true},
		// An atomic in a struct.
		{"type S struct{ ready int32 }\n\nvar s = &S{}\n\n" + tr + "func h() { c := s; for atomic.LoadInt32(&c.ready) == 0 { } }", true},
		{"type S struct{ ready int32 }\n\nvar s = &S{}\n\nfunc wt(c *S) { for atomic.LoadInt32(&c.ready) == 0 { } }\n\n" + tr + "func h() { wt(s) }", true},
		{"type S struct{ ready int32 }\n\nvar s = &S{}\n\nfunc get() *S { return s }\n\nfunc (c *S) wt() { for atomic.LoadInt32(&c.ready) == 0 { } }\n\n" + tr + "func h() { get().wt() }", true},
		{"type S struct{ ready *int32 }\n\nvar s = S{new(int32)}\n\n" + tr + "func h() { p := s.ready; for atomic.LoadInt32(p) == 0 { } }", true},
		{"var m = map[string]*int32{}\n\n" + tr + "func h() { p := m[\"a\"]; for atomic.LoadInt32(p) == 0 { } }", true},
		{"var a [2]int32\n\nfunc wt(p []int32) { for atomic.LoadInt32(&p[0]) == 0 { } }\n\n" + tr + "func h() { wt(a[:]) }", true},
		{"type S struct{ ready int32 }\n\nvar s = &S{}\n\nfunc wt(c *S) { for atomic.LoadInt32(&c.ready) == 0 { } }\n\n" + tr + "func h() { f := wt; f(s) }", true},
		{"var mu sync.RWMutex\n\n" + tr + "func h() { l := mu.RLocker(); l.Lock(); l.Unlock() }", true},
		{"type S struct{ ready int32 }\n\nvar s = &S{}\n\nfunc get() (r *S) { r = s; return }\n\nfunc (c *S) wt() { for atomic.LoadInt32(&c.ready) == 0 { } }\n\n" + tr + "func h() { c := get(); c.wt() }", true},
		{"type S struct{ ready int32 }\n\nvar s = &S{}\n\nfunc get() (*S, error) { return s, nil }\n\nfunc (c *S) wt() { for atomic.LoadInt32(&c.ready) == 0 { } }\n\n" + tr + "func h() { c, _ := get(); c.wt() }", true},
		{"type S struct{ ready int32 }\n\nvar s = &S{}\n\nfunc id(c *S) *S { return c }\n\nfunc (c *S) wt() { for atomic.LoadInt32(&c.ready) == 0 { } }\n\n" + tr + "func h() { id(id(s)).wt() }", true},
		{"type S struct{ mu sync.Mutex }\n\nvar s = &S{}\n\nfunc next(c *S) *S { return c }\n\n" + tr + "func h() { c := s; c = next(c); c.mu.Lock() }", true},
		{"var mu sync.RWMutex\n\nfunc k(l sync.Locker) { l.Lock() }\n\n" + tr + "func h() { k(mu.RLocker()) }", true},
		{"var w []int32\n\nfunc k(p []int32) { atomic.LoadInt32(&p[0]) }\n\n" + tr + "func h() { k(w) }", true},
		{"func k(c chan int) { <-c }\n\n" + tr + "func h() { var x any = make(chan int); c, _ := x.(chan int); k(c) }", true},
		// Something of the body itself that other code gets.
		{"var cur atomic.Pointer[chan int]\n\n" + tr + "func h() { c := make(chan int); cur.Store(&c); <-c }", true},
		{"var cur atomic.Pointer[chan int]\n\nfunc pub(c chan int) { cur.Store(&c) }\n\n" + tr + "func h() { c := make(chan int); pub(c); <-c }", true},
		{"type T struct{ c chan int }\n\nvar cur atomic.Pointer[T]\n\n" + tr + "func h() { v := &T{make(chan int)}; cur.Swap(v); <-v.c }", true},
		{"var cur atomic.Pointer[sync.WaitGroup]\n\n" + tr + "func h() { w := &sync.WaitGroup{}; w.Add(1); cur.Store(w); w.Wait() }", true},
		{"var m sync.Map\n\n" + tr + "func h() { c := make(chan int); m.Store(1, c); <-c }", true},
		{"var cur atomic.Pointer[context.CancelFunc]\n\n" + tr + "func h() { c, cancel := context.WithCancel(context.Background()); cur.Store(&cancel); for c.Err() == nil { } }", true},
		{"var f = (*atomic.Pointer[chan int]).Store\n\nvar cur atomic.Pointer[chan int]\n\n" + tr + "func h() { c := make(chan int); f(&cur, &c); <-c }", true},
		{"var cur atomic.Pointer[chan int]\n\n" + tr + "func h() { c := make(chan int); f := cur.Store; f(&c); <-c }", true},
		{"var cur atomic.Pointer[int32]\n\n" + tr + "func h() { p := new(int32); cur.Store(p); for atomic.LoadInt32(p) == 0 { } }", true},
		{"type W struct{ n int32 }\n\nvar cur sync.Map\n\nfunc pub(w *W) { cur.Store(1, w) }\n\n" + tr + "func h() { w := &W{}; pub(w); for atomic.LoadInt32(&w.n) == 0 { } }", true},
		{"var r struct{ p *int32; f int32 }\n\n" + tr + "func h() { p := new(int32); r.p = p; atomic.StoreInt32(&r.f, 1); for atomic.LoadInt32(p) == 0 { } }", true},
		{"var r struct{ p unsafe.Pointer }\n\n" + tr + "func h() { p := new(int32); atomic.StorePointer(&r.p, unsafe.Pointer(p)); for atomic.LoadInt32(p) == 0 { } }", true},
		{"var r struct{ p unsafe.Pointer }\n\n" + tr + "func h() { w := &sync.WaitGroup{}; w.Add(1); atomic.StorePointer(&r.p, unsafe.Pointer(w)); w.Wait() }", true},
		{"type S struct{ ready *int32 }\n\ntype T struct{ s *S }\n\nvar s = &S{new(int32)}\n\n" + tr + "func h() { t := &T{}; t.s = s; for atomic.LoadInt32(t.s.ready) == 0 { } }", true},
		{"type S struct{ ready *int32 }\n\ntype T struct{ s *S }\n\nvar s = &S{new(int32)}\n\nfunc New() *T { t := &T{}; t.s = s; return t }\n\n" + tr + "func h() { t := New(); for atomic.LoadInt32(t.s.ready) == 0 { } }", true},
		{"type T struct{ p *int32 }\n\nvar n struct{ x int32 }\n\n" + tr + "func h() { t := &T{}; t.p = &n.x; for atomic.LoadInt32(t.p) == 0 { } }", true},
		{"var ws []*int32\n\n" + tr + "func h() { c := append([]*int32(nil), ws...); for atomic.LoadInt32(c[0]) == 0 { } }", true},
		{"var ws []*int32\n\n" + tr + "func h() { c := make([]*int32, 1); copy(c, ws); for atomic.LoadInt32(c[0]) == 0 { } }", true},
		{"var a [2]int32\n\ntype T struct{ s []int32 }\n\n" + tr + "func h() { t := &T{}; t.s = a[:]; for atomic.LoadInt32(&t.s[0]) == 0 { } }", true},
		// An interface with a type of another package.
		{"type B interface{ block(); Wait2() }\n\ntype X struct{}\n\nfunc (X) block() {}\n\nfunc (X) Wait2() {}\n\nvar b B\n\nfunc Set(x B) { b = x }\n\n" + tr + "func h() { b.Wait2() }", true},
		{"type B interface{ Block() }\n\nvar b B\n\nfunc Set(x B) { b = x }\n\n" + tr + "func h() { b.Block() }", true},
		{"type B interface{ Block() }\n\ntype E struct{}\n\nfunc (E) Block() {}\n\nvar X B = E{}\n\n" + tr + "func h() { X.Block() }", true},
		{"type B interface{ Block() }\n\ntype E struct{}\n\nfunc (E) Block() {}\n\nfunc mk() B { return E{} }\n\nvar b = mk()\n\n" + tr + "func h() { b.Block() }", true},
		{"type B interface{ Block() }\n\nvar b *B\n\n" + tr + "func h() { (*b).Block() }", true},
		{"type B interface{ Block() }\n\nvar X struct{ b B }\n\n" + tr + "func h() { X.b.Block() }", true},
		{"type B interface{ Block() }\n\ntype E struct{}\n\nfunc (E) Block() {}\n\nvar b B = E{}\n\nfunc Set() *B { return &b }\n\n" + tr + "func h() { b.Block() }", true},
		{"var out io.Writer = os.Stdout\n\nfunc Set(w io.Writer) { out = w }\n\n" + tr + "func h() { out.Write(nil) }", true},
		{"var l = list.New()\n\n" + tr + "func h() { l.Front().Value.(func())() }", true},
		// accepted
		{"var tab = []int{1, 2}\n\nvar x int32\n\nfunc l() int32 { return atomic.LoadInt32(&x) }\n\n" + tr + "func h() { for _, v := range tab { println(v) } }", false},
		{"var s = struct{ n *int }{new(int)}\n\n" + tr + "func h() { t := s; println(*t.n) }", false},
		{"var f func()\n\nvar n int\n\n" + tr + "func h() { f = nil; n = 2 }", false},
		{"var typ = reflect.TypeOf(1)\n\n" + tr + "func h() { println(typ.String()) }", false},
		{"type S struct{ m map[int]int; mu sync.Mutex }\n\nfunc New() (*S, error) { return &S{m: map[int]int{}}, nil }\n\nfunc (s *S) Set(k int) { s.mu.Lock(); s.m[k] = k; s.mu.Unlock() }\n\n" + tr + "func h() { s, err := New(); if err != nil { return }; s.Set(1) }", false},
		{"var out io.Writer = os.Stdout\n\n" + tr + "func h() { out.Write(nil) }", false},
		{"type B interface{ Block() }\n\ntype E struct{}\n\nfunc (E) Block() {}\n\ntype D struct{}\n\nfunc (D) Block() {}\n\nvar b B = E{}\n\nfunc Use() { b = D{} }\n\n" + tr + "func h() { b.Block() }", false},
		{"type B interface{ block() }\n\nvar b B\n\nfunc Set(x B) { b = x }\n\n" + tr + "func h() { b.block() }", false},
		{"type S struct{ ready int32 }\n\nfunc wt(c *S) { for atomic.LoadInt32(&c.ready) == 0 { } }\n\n" + tr + "func h() { s := &S{}; go atomic.StoreInt32(&s.ready, 1); wt(s) }", false},
		{"var n atomic.Int32\n\n" + tr + "func h() { n.Store(1) }", false},
		{"var w sync.WaitGroup\n\n" + tr + "func h() { w.Add(1); w.Done() }", false},
		{"func k(m *sync.Map) { m.Load(1) }\n\n" + tr + "func h() { n := &sync.Map{}; k(n) }", false},
		{"type L interface{ Load() *int; Store(*string) }\n\ntype E struct{}\n\nfunc (E) Load() *int { return nil }\n\nfunc (E) Store(*string) {}\n\nvar l L = E{}\n\n" + tr + "func h() { l.Load() }", false},
		{"type B struct{ n int }\n\nfunc (b *B) Write(p []byte) (int, error) { return 0, nil }\n\nvar out io.Writer = &B{}\n\n" + tr + "func h() { out.Write(nil) }", false},
		{"var now = time.Now\n\n" + tr + "func h() { now() }", false},
		{"var f func()\n\nvar fs []func()\n\n" + tr + "func h() { println(f == nil, len(fs), cap(fs)) }", false},
		{"func k(m *sync.Map) { m.Load(1) }\n\nfunc n() *sync.Map { return new(sync.Map) }\n\n" + tr + "func h() { k(&sync.Map{}); k(n()) }", false},
		{"type L interface{ Load() string }\n\ntype E struct{}\n\nfunc (E) Load() string { return \"\" }\n\nvar l L = E{}\n\n" + tr + "func h() { l.Load() }", false},
		{"type L interface{ Err() error; Next() bool }\n\nfunc k(l L) { l.Err() }\n\n" + tr + "func h() { k(nil) }", false},
		{"func k(m *atomic.Int32) { m.Load() }\n\n" + tr + "func h() { k(&atomic.Int32{}); k(new(atomic.Int32)) }", false},
		{"func k(m *sync.Map) { m.Load(1) }\n\n" + tr + "func h() { var m sync.Map; k(&m) }", false},
		{"type S struct{ m map[int]int; mu sync.Mutex }\n\nfunc New() *S { return &S{m: map[int]int{}} }\n\nfunc (s *S) Set(k int) { s.mu.Lock(); s.m[k] = k; s.mu.Unlock() }\n\n" + tr + "func h() { s := New(); s.Set(1) }", false},
		{tr + "func h() { fs := []func(){func() {}}; for _, f := range fs { f() } }", false},
		{tr + "func h() { cs := []chan int{make(chan int, 1)}; for _, c := range cs { c <- 1 } }", false},
		{tr + "func h() { cs := map[int]chan int{}; cs[1] = make(chan int, 1); cs[1] <- 1 }", false},
		{tr + "func h() { ctx, cancel := context.WithCancel(context.Background()); defer cancel(); _ = ctx }", false},
		{"type W struct{ mu sync.Mutex; n int }\n\nfunc (w *W) run() { w.mu.Lock(); w.n++; w.mu.Unlock() }\n\n" + tr + "func h() { w := &W{}; w.run() }", false},
		{"var n = 1\n\nvar names = []string{\"a\"}\n\n" + tr + "func h() { _ = names[0]; println(n) }", false},
		{"var errX = errors.New(\"x\")\n\n" + tr + "func h() { println(errX.Error()) }", false},
		{tr + "func h() { fmt.Fprintln(os.Stderr, \"x\") }", false},
		{tr + "func h() { http.Get(\"x\") }", false},
		{tr + "func h() { log.Println(\"x\") }", false},
		{tr + "func h() { sort.Slice([]int{1}, func(i, j int) bool { return i < j }) }", false},
		{"var re = regexp.MustCompile(\"x\")\n\n" + tr + "func h() { re.MatchString(\"x\") }", false},
		{tr + "func h() { os.ReadFile(\"x\") }", false},
	} {
		code := strings.ReplaceAll(strings.ReplaceAll(c.code, tr, ""), "func h()", "func H()")
		src := "package sig\n\n"
		for _, path := range []string{"container/list", "context", "errors", "fmt", "io", "log", "net/http", "os", "reflect", "regexp", "sort", "sync", "sync/atomic", "time", "unsafe", "weak"} {
			if strings.Contains(c.code, path[strings.LastIndex(path, "/")+1:]+".") {
				src += "import \"" + path + "\"\n\n"
			}
		}
		dir := writeFiles(t, map[string]string{"go.mod": "module m\n\ngo 1.24\n", "sig/s.go": src + code + "\n",
			"p/p.go": "package p\n\nimport \"m/sig\"\n\ntype G struct{ N int }\n\n" + tr + "func h() { sig.H() }" + same + "\n"})
		_, err := Dir(filepath.Join(dir, "p"), Options{})
		got := err != nil && strings.Contains(err.Error(), "(issue #1556)")
		if got != c.bad || !c.bad && err != nil {
			t.Errorf("%s\n\terror = %v, want an error of issue #1556: %v", code, err, c.bad)
		}
	}
}

// TestAcquiresGiven has trusted functions that give a parameter to a function that waits for it.
func TestAcquiresGiven(t *testing.T) {
	const tr = "//lean:trusted\n//lean:ensures true\n"
	for _, c := range []struct{ p, sig, call string }{
		{"m *sync.Mutex", "func K(m *sync.Mutex) { m.Unlock(); m.Lock() }", "sig.K(m)"},
		{"m *sync.Mutex", "func K(m sync.Locker) { m.Unlock(); m.Lock() }", "sig.K(m)"},
		{"m *sync.Mutex", "type L interface{ Lock(); Unlock() }\n\nfunc K(m L) { m.Unlock(); m.Lock() }", "sig.K(m)"},
		{"m *sync.Mutex", "func K(m any) { m.(*sync.Mutex).Unlock(); m.(*sync.Mutex).Lock() }", "sig.K(m)"},
		{"m *sync.Mutex", "func K(m any) { n := m.(*sync.Mutex); n.Unlock(); n.Lock() }", "sig.K(m)"},
		{"m *sync.Mutex", "type T struct{ m *sync.Mutex }\n\nfunc New(m *sync.Mutex) *T { return &T{m} }\n\nfunc (t *T) Do() { t.m.Unlock(); t.m.Lock() }", "sig.New(m).Do()"},
		{"m *sync.Mutex", "type T struct{ *sync.Mutex }", "(sig.T{m}).Lock()"},
		{"m *sync.Mutex", "func K(f, g func()) { f(); g() }", "sig.K(m.Unlock, m.Lock)"},
		{"m *atomic.Int32", "func K(m *atomic.Int32) { for m.Load() == 0 { } }", "sig.K(m)"},
		{"m context.Context", "func K(m context.Context) { for m.Err() == nil { } }", "sig.K(m)"},
		{"m context.Context", "func K(m context.Context) { <-m.Done() }", "sig.K(m)"},
		{"m *io.PipeReader", "func K(m *io.PipeReader) { m.Read(nil) }", "sig.K(m)"},
		{"m *io.PipeWriter", "func K(m *io.PipeWriter) { m.Write(nil) }", "sig.K(m)"},
		{"m context.Context", "func K(m any) { for m.(interface{ Err() error }).Err() == nil { } }", "sig.K(m)"},
		{"m context.Context", "func K() {}", "for m.Err() == nil { }"},
		{"m *int32", "func K(m *int32) { for atomic.LoadInt32(m) == 0 { } }", "sig.K(m)"},
		{"m *int32", "func K(m unsafe.Pointer) { for atomic.LoadInt32((*int32)(m)) == 0 { } }", "sig.K(unsafe.Pointer(m))"},
		{"m *sync.WaitGroup", "func K(m *sync.WaitGroup) { m.Wait() }", "sig.K(m)"},
		{"m *sync.WaitGroup", "func K(m interface{ Wait() }) { m.Wait() }", "sig.K(m)"},
		{"m *sync.Map", "func K(m *sync.Map) { m.Load(1) }", "sig.K(m)"},
		{"m *sync.Mutex", "type L interface{ Lock(); Name() string }\n\ntype E struct{ *sync.Mutex }\n\nfunc (E) Name() string { return \"\" }\n\nfunc K(m *sync.Mutex) { k(E{m}) }\n\nfunc k(l L) { l.Lock() }", "sig.K(m)"},
		{"m *sync.Mutex", "type T struct{ M *sync.Mutex }\n\nfunc id(t *T) *T { return t }\n\nfunc K(m *sync.Mutex) { k(id(&T{m})) }\n\nfunc k(t *T) { t.M.Lock() }", "sig.K(m)"},
		{"m *sync.Mutex", "type L interface{ Err() error; Done() <-chan struct{}; Deadline() (time.Time, bool) }\n\nfunc K(l L) { l.Err() }\n\nfunc J(l any) { K(l.(L)) }", "sig.J(m)"},
		{"m *atomic.Pointer[int]", "type L interface{ Load() *int; Swap(*int) *int }\n\nfunc K(l L) { l.Load() }", "sig.K(m)"},
		{"m *sync.Mutex", "func K(c context.Context) { context.Cause(c) }\n\nfunc J(c any) { K(c.(context.Context)) }", "sig.J(m)"},
		{"m *sync.Pool", "func K(m *sync.Pool) { m.Get() }", "sig.K(m)"},
		{"m *atomic.Int32", "type L interface{ Load() int32 }\n\nfunc K(m L) { for m.Load() == 0 { } }", "sig.K(m)"},
		{"m *sync.Mutex", "type T struct{ M *sync.Mutex }\n\nfunc (t *T) Do() { t.M.Unlock(); t.M.Lock() }", "w := &sig.T{m}; w.Do()"},
		{"m *sync.Mutex", "func J(m *sync.Mutex) { K(m) }\n\nfunc K(m sync.Locker) { m.Unlock(); m.Lock() }", "sig.J(m)"},
		{"m *sync.Mutex", "func K(m sync.Locker) { m.Unlock(); m.Lock() }", "var l sync.Locker; l = m; sig.K(l)"},
		{"m *sync.Mutex", "func K(m sync.Locker) { m.Unlock(); m.Lock() }", "f := sig.K; f(m)"},
		{"m *sync.Mutex", "func K(m []sync.Locker) { for _, m := range m { m.Unlock(); m.Lock() } }", "sig.K([]sync.Locker{m})"},
	} {
		imp := func(code string) (out string) {
			for _, path := range []string{"context", "io", "sync", "sync/atomic", "time", "unsafe", "m/sig"} {
				if strings.Contains(code, path[strings.LastIndex(path, "/")+1:]+".") {
					out += "import \"" + path + "\"\n\n"
				}
			}
			return out
		}
		body := "type G struct{ N int }\n\n" + tr + "func hh(" + c.p + ") { " + c.call + " }\n\n//lean:requires g != nil\nfunc Same(" + c.p + ", g *G) bool { x := g.N; hh(m); return x == g.N }\n"
		dir := writeFiles(t, map[string]string{"go.mod": "module m\n\ngo 1.24\n", "sig/s.go": "package sig\n\n" + imp(c.sig) + c.sig + "\n",
			"p/p.go": "package p\n\n" + imp(body) + body})
		_, err := Dir(filepath.Join(dir, "p"), Options{})
		if err == nil || !strings.Contains(err.Error(), "(issue #1556)") {
			t.Errorf("%s | %s | %s: %.200v", c.p, c.sig, c.call, err)
		}
	}
}

// TestAcquiresOwn has a trusted function that gives what it made itself to a function that locks.
func TestAcquiresOwn(t *testing.T) {
	for _, body := range []string{"k(&sync.Map{})", "n := &sync.Map{}; k(n)", "k(new(sync.Map))", "var n sync.Map; k(&n)", "n := &sync.Map{}; m.Unlock(); k(n)", "n := &sync.Map{}; if m != nil { k(n) }"} {
		src := "package p\n\nimport \"sync\"\n\ntype G struct{ N int }\n\nfunc k(m *sync.Map) { m.Load(1) }\n\n//lean:trusted\nfunc h(m *sync.Mutex) { " + body + " }\n\n//lean:requires g != nil\nfunc Same(m *sync.Mutex, g *G) bool { x := g.N; h(m); return x == g.N }\n"
		if _, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{}); err != nil && strings.Contains(err.Error(), "(issue #1556)") {
			t.Errorf("%s: error = %v", body, err)
		}
	}
}

// TestAcquiresCopied has trusted functions that put a parameter in a variable of their own, and give
// that one to a function that locks it.
func TestAcquiresCopied(t *testing.T) {
	const sig = "package sig\n\nimport \"sync\"\n\ntype T struct{ L sync.Locker }\n\nfunc K(ls ...sync.Locker) { for _, l := range ls { l.Unlock(); l.Lock() } }\n\nfunc KA(l [1]sync.Locker) { for _, l := range l { l.Unlock(); l.Lock() } }\n\nfunc KT(t *T) { l := t.L; l.Lock() }\n\nfunc KV(t T) { l := t.L; l.Lock() }\n\nfunc (t *T) Set(l sync.Locker) { t.L = l }\n\nfunc (t T) Do() { l := t.L; l.Lock() }\n\nfunc F(f func()) { f() }\n"
	for _, b := range []string{
		"a := []sync.Locker{nil}; a[0] = m; sig.K(a...)",
		"var a [1]sync.Locker; a[0] = m; sig.KA(a)",
		"var t sig.T; t.L = m; sig.KV(t)",
		"var t sig.T; t.L = m; sig.KT(&t)",
		"t := &sig.T{}; t.L = m; sig.KT(t)",
		"t := &sig.T{}; p := &t.L; *p = m; sig.KT(t)",
		"t := &sig.T{}; t.Set(m); sig.KT(t)",
		"t := &sig.T{}; t.Set(m); f := t.Do; f()",
		"t := &sig.T{}; t.Set(m); sig.F(t.Do)",
		"var ls []sync.Locker; ls = append(ls, m); sig.K(ls...)",
		"var a [1]sync.Locker; for _, a[0] = range []sync.Locker{m} { }; sig.KA(a)",
		"var a [1]sync.Locker; copy(a[:], []sync.Locker{m}); sig.KA(a)",
		"f := func() { l := sync.Locker(m); l.Lock() }; sig.F(f)",
	} {
		dir := writeFiles(t, map[string]string{"go.mod": "module m\n\ngo 1.24\n", "sig/s.go": sig,
			"p/p.go": "package p\n\nimport (\n\t\"sync\"\n\t\"m/sig\"\n)\n\ntype G struct{ N int }\n\nvar _ sig.T\n\n//lean:trusted\n//lean:requires m != nil\n//lean:ensures true\nfunc hh(m *sync.Mutex) { " + b + " }\n\n//lean:requires g != nil && m != nil\nfunc Same(m *sync.Mutex, g *G) bool { x := g.N; hh(m); return x == g.N }\n"})
		_, err := Dir(filepath.Join(dir, "p"), Options{})
		if err == nil || !strings.Contains(err.Error(), "(issue #1556)") {
			t.Errorf("%s: %.250v", b, err)
		}
	}
}

// TestAcquiresWords has a word of one package that another package waits for.
func TestAcquiresWords(t *testing.T) {
	const k = "package k\n\nimport \"sync/atomic\"\n\nvar cur atomic.Pointer[int32]\n\nvar w = new(int32)\n\ntype T struct{ P *int32 }\n\nfunc Pub(p *int32) { cur.Store(p) }\n\nfunc Fill(t *T) { t.P = w }\n\nfunc (t *T) Set() { t.P = w }\n\nfunc Num() int32 { return *w }\n"
	for _, tc := range []struct {
		body string
		bad  bool
	}{
		{"p := new(int32); k.Pub(p); for atomic.LoadInt32(p) == 0 { }", true},
		{"t := &k.T{}; k.Fill(t); for atomic.LoadInt32(t.P) == 0 { }", true},
		{"t := &k.T{}; t.Set(); for atomic.LoadInt32(t.P) == 0 { }", true},
		{"p := new(int32); k.Pub(p)", false},
	} {
		imp := "import \"m/k\"\n\n"
		if tc.bad {
			imp += "import \"sync/atomic\"\n\n"
		}
		dir := writeFiles(t, map[string]string{"go.mod": "module m\n\ngo 1.24\n", "k/k.go": k, "sig/s.go": "package sig\n\n" + imp + "func H() { " + tc.body + " }\n",
			"p/p.go": "package p\n\nimport \"m/sig\"\n\ntype G struct{ N int }\n\n//lean:trusted\n//lean:ensures true\nfunc h() { sig.H() }\n\n//lean:requires g != nil\nfunc Same(g *G) bool { x := g.N; h(); return x == g.N }\n"})
		_, err := Dir(filepath.Join(dir, "p"), Options{})
		if got := err != nil && strings.Contains(err.Error(), "(issue #1556)"); got != tc.bad || !tc.bad && err != nil {
			t.Errorf("%s\n\terror = %v, want an error of issue #1556: %v", tc.body, err, tc.bad)
		}
	}
}
