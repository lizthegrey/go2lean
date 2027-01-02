package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// otherWaitModules are two modules that the program of TestOtherModuleWaits imports.
var otherWaitModules = map[string]string{
	"go.mod": "module m\n\ngo 1.24\n\nrequire (\n\tother v0.0.0\n\tthird v0.0.0\n)\n\nreplace (\n\tother => ./other\n\tthird => ./third\n)\n",

	"third/go.mod": "module third\n\ngo 1.24\n",
	"third/t.go": `package third

var C = make(chan int)

func Wait() { <-C }

func Recv[T any](c chan T) T { return <-c }

// T has a channel, and hidden has one that only its value shows.
type T struct{ c chan int }

func (t *T) Wait() { <-t.c }

var hidden any = &T{make(chan int)}

func Run(f func(*T)) { f(hidden.(*T)) }
`,

	"other/go.mod": "module other\n\ngo 1.24\n\nrequire third v0.0.0\n",
	"other/in/in.go": `package in

var c = make(chan int)

func Wait() { <-c }
func Make() func() { return func() { <-c } }

var F = func() { <-c }
`,
	"other/hook/hook.go": `package hook

var Hook func()

func Call() {
	if Hook != nil {
		Hook()
	}
}
`,
	"other/cache/cache.go": `package cache

import (
	"sync"
	"sync/atomic"
)

var (
	mu    sync.Mutex
	cache sync.Map
	once  sync.Once
	count atomic.Int64
)

func Count() int64 { mu.Lock(); defer mu.Unlock(); once.Do(func() {}); cache.Load(1); return count.Add(1) }
`,
	"other/sig/sig.go": `package sig

import (
	"context"
	"fmt"
	"sync"
	"time"

	"other/in"
	"third"
)

var (
	req, done = make(chan int), make(chan int)
	group     = new(sync.WaitGroup)
	cond      = sync.NewCond(new(sync.Mutex))
	lock      Lock
	pool      sync.Pool
	timeout   time.Duration // fmt can call its String, a method of the library
	def       = New()
)

func Step() { req <- 1; <-done }
func Group() { group.Wait() }
func Cond() { cond.L.Lock(); cond.Wait(); cond.L.Unlock() }
func Inner() { in.Wait() }
func Third() { third.Wait() }
func Deep() { deep() }
func deep() { Step() }
func Ctx(ctx context.Context) { <-ctx.Done() }
func Pause(m *sync.Mutex) { m.Unlock(); m.Lock() }
func Range(c <-chan int) { for range c { } }
func Nap() { time.Sleep(1); <-time.After(1) }

// S waits for its channel.
type S struct {
	c chan int
	w *sync.WaitGroup
}

func New() *S { return &S{c: make(chan int)} }
func Default() *S { return def }
func (s *S) Step() { <-s.c }
func (s *S) group() { s.w.Wait() }

func Field() { s := New(); s.c = req; s.Step() }
func Group2() { s := &S{}; s.w = group; s.group() }
func Own() { s := New(); go func() { s.c <- 1 }(); s.Step() }
func Own2() { c := make(chan int); go func() { close(c) }(); <-c }
func Own3() { var w sync.WaitGroup; w.Add(1); go w.Done(); w.Wait() }

func run(f func(*S), s *S) { f(s) }
func Value() { run((*S).Step, def) }
var hidden interface{ Step() } = New()
func pick() *S { s, _ := hidden.(*S); return s }
func (s *S) take(n int) { <-s.c }
func Value3() { f := pick().take; f(1) }
func Value4() { third.Run(wait) }
func wait(t *third.T) { t.Wait() }
func Value2() { f := def.Step; f() }

// A lexer with its own channel and its state functions as values.
type lexer struct {
	s     state
	items chan item
}
type item struct {
	n   int
	err error
}
type bad struct{ v any }

func (b bad) Error() string { return "bad" }
func (l *lexer) emit(i item) { l.items <- i }
func (l *lexer) skip(f func(int) bool) { l.items <- item{}; f(1) }
func odd(n int) bool { return n%2 == 1 }

type parser struct{ l *lexer }

func (p *parser) parse() { i := p.l.next(); p.l.emit(i); p.l.skip(odd); p.l.next() }
func Parse() { p := &parser{l: newLexer()}; p.parse() }
type state func(*lexer) state

func start(l *lexer) state { l.items <- item{n: 1}; return start }
func (l *lexer) next() item {
	for {
		select {
		case i := <-l.items:
			return i
		default:
			l.s = l.s(l)
		}
	}
}
func newLexer() *lexer { return &lexer{s: start, items: make(chan item, 9)} }
func Lex() int { l := &lexer{s: start, items: make(chan item, 2)}; return l.next().n }
func Print(v any) string { return fmt.Sprint(v) }


func Hold() { lock.Lock() }
func Do() { lock.Do() }
func Pool() { pool.Put(&lock) }
type embeds struct{ sync.Mutex }

func (e *embeds) do() { e.Lock(); defer e.Unlock() }

var emb embeds

func Embedded() { emb.do() }
func Do2() { lock.Lock(); defer lock.Unlock() }

// Lock is a mutex.
type Lock struct{ mu sync.Mutex }

func (l *Lock) Lock() { l.mu.Lock() }
func (l *Lock) Unlock() { l.mu.Unlock() }
func (l *Lock) Do() { l.mu.Lock(); defer l.mu.Unlock() }
`,
	"q/q.go": `package q

import (
	"other/cache"
	"other/sig"
)

//lean:trusted
//lean:ensures true
func Wait() { sig.Step() }

//lean:trusted
//lean:ensures true
func Count() { cache.Count() }
`,
}

// TestOtherModuleWaits has trusted functions that call another module, and a caller that can reach
// shared memory, and tells if the call is an error (issue #1183).
func TestOtherModuleWaits(t *testing.T) {
	t.Parallel()
	const trusted = "//lean:trusted\n//lean:ensures true\n"
	const same = "\n\n//lean:requires g != nil\nfunc Same(g *G) bool { x := g.N; h(); return x == g.N }"
	for _, tc := range []struct {
		name, code string
		bad        bool
	}{
		{"a channel", trusted + "func h() { sig.Step() }" + same, true},
		{"a WaitGroup", trusted + "func h() { sig.Group() }" + same, true},
		{"a Cond", trusted + "func h() { sig.Cond() }" + same, true},
		{"another package there", trusted + "func h() { sig.Inner() }" + same, true},
		{"a third module", trusted + "func h() { sig.Third() }" + same, true},
		{"a function that it calls", trusted + "func h() { sig.Deep() }" + same, true},
		{"a field", trusted + "func h() { sig.Field() }" + same, true},
		{"a group in a field", trusted + "func h() { sig.Group2() }" + same, true},
		{"a function value there", trusted + "func h() { sig.Value() }" + same, true},
		{"a method value there", trusted + "func h() { sig.Value2() }" + same, true},
		{"a method value of a hidden value", trusted + "func h() { sig.Value3() }" + same, true},
		{"a function value for a third module", trusted + "func h() { sig.Value4() }" + same, true},
		{"a writer of the log", "type W struct{}\n\nfunc (W) Write(b []byte) (int, error) { sig.Step(); return len(b), nil }\n\nfunc init() { log.SetOutput(W{}) }\n\n//lean:requires g != nil\nfunc Same(g *G) bool { x := g.N; log.Print(1); return x == g.N }", true},
		{"a function value", trusted + "func h() { f := sig.Step; f() }" + same, true},
		{"a value of the other module", trusted + "func h() { sig.Default().Step() }" + same, true},
		{"a variable", "var s = sig.New()\n\n" + trusted + "func h() { s.Step() }" + same, true},
		{"an interface", "type I interface{ Step() }\n\nvar i I = sig.New()\n\n" + trusted + "func h() { i.Step() }" + same, true},
		{"a lock", "var l sig.Lock\n\n" + trusted + "func h() { l.Lock(); l.Unlock() }" + same, true},
		{"a trusted function of another package", "//lean:requires g != nil\nfunc Same(g *G) bool { x := g.N; q.Wait(); return x == g.N }", true},
		{"a parameter of the trusted function", trusted + "func h(g *G) { sig.Step() }\n\n//lean:requires g != nil\nfunc Same(g *G) bool { x := g.N; h(g); return x == g.N }", true},
		{"a lock there", trusted + "func h() { sig.Hold() }" + same, true},
		{"a generic function", "var c = make(chan int)\n\n" + trusted + "func h() { third.Recv(c) }" + same, true},
		{"a mutex", trusted + "func hh(m *sync.Mutex) { sig.Pause(m) }\n\n//lean:requires m != nil\nfunc Same(m *sync.Mutex, g *G) bool { x := g.N; hh(m); return x == g.N }", true},

		{"its own value", trusted + "func h() { sig.Own() }" + same, false},
		{"its own channel", trusted + "func h() { sig.Own2() }" + same, false},
		{"its own group", trusted + "func h() { sig.Own3() }" + same, false},
		{"a value of the body", trusted + "func h() { go sig.New().Step() }" + same, false},
		{"a lexer", trusted + "func h() { sig.Lex() }" + same, false},
		{"a lexer in a parser", trusted + "func h() { sig.Parse() }" + same, false},
		{"a method of the library", trusted + "func h() { sig.Print(1) }" + same, false},
		{"the clock", trusted + "func h() { sig.Nap() }" + same, false},
		{"a mutex of the body", trusted + "func h() { var m sync.Mutex; m.Lock(); sig.Pause(&m) }" + same, false},
		{"a context of the body", trusted + "func h() { sig.Ctx(context.Background()) }" + same, false},
		{"no shared memory", trusted + "func h() { sig.Step() }\n\nfunc Same(n int) { h() }", false},
		// docs/trust.md has these as an assumption.
		{"a cache", trusted + "func h() { cache.Count() }" + same, false},
		{"a cache of another package", "//lean:requires g != nil\nfunc Same(g *G) bool { x := g.N; q.Count(); return x == g.N }", false},
		{"a lock that it lets go of", trusted + "func h() { sig.Do() }" + same, false},
		{"a lock of its own type that it lets go of", trusted + "func h() { sig.Do2() }" + same, false},
		{"a pool with a lock", trusted + "func h() { sig.Pool() }" + same, false},
		{"a struct with a lock in it", trusted + "func h() { sig.Embedded() }" + same, false},
		{"a hook", trusted + "func h() { hook.Call() }" + same, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			src := "package p\n\n"
			for _, path := range []string{"context", "log", "m/q", "other/cache", "other/hook", "other/sig", "sync", "third"} {
				if strings.Contains(tc.code, path[strings.LastIndex(path, "/")+1:]+".") {
					src += "import \"" + path + "\"\n\n"
				}
			}
			files := map[string]string{"p/p.go": src + "type G struct{ N int }\n\n" + tc.code + "\n"}
			for name, text := range otherWaitModules {
				files[name] = text
			}
			_, err := Dir(filepath.Join(writeFiles(t, files), "p"), Options{})
			if got := err != nil && (strings.Contains(err.Error(), "(issue #1556)") || strings.Contains(err.Error(), "(issue #1640)")); got != tc.bad || !tc.bad && err != nil {
				t.Errorf("error = %v, want an error of issue #1556 or #1640: %v", err, tc.bad)
			}
		})
	}
}

// TestOtherModuleStoredWaits has a function in a variable of another module that a trusted function
// runs. Each form is the only one of its module.
func TestOtherModuleStoredWaits(t *testing.T) {
	t.Parallel()
	const c = "var c, d = make(chan int), make(chan int)\n\n"
	for _, tc := range []struct {
		name, code string
		bad        bool
	}{
		{"a literal", c + "var f = func() { c <- 1; <-d }\n\nfunc Call() { f() }", true},
		{"a map", c + "var f = map[string]func(){\"a\": func() { c <- 1; <-d }}\n\nfunc Call() { f[\"a\"]() }", true},
		{"two literals with one channel", "var put, take = pair()\n\nfunc pair() (a, b func()) {\n\tc := make(chan int)\n\treturn func() { c <- 1 }, func() { <-c }\n}\n\nfunc Call() { take() }", true},
		{"a literal with a WaitGroup around it", "var f = make1()\n\nfunc make1() func() {\n\tvar w sync.WaitGroup\n\tw.Add(1)\n\treturn func() { w.Wait() }\n}\n\nfunc Call() { f() }", true},
		{"a literal with a struct around it", "type S struct{ w sync.WaitGroup }\n\nvar f = make1()\n\nfunc make1() func() {\n\tvar s S\n\ts.w.Add(1)\n\treturn func() { s.w.Wait() }\n}\n\nfunc Call() { f() }", true},
		{"a literal that calls a function", c + "func wait(c chan int) { <-c }\n\nvar f = func() { wait(c) }\n\nfunc Call() { f() }", true},
		{"a literal that calls a method", "type S struct{ c chan int }\n\nfunc (s *S) wait() { <-s.c }\n\nvar f = make1()\n\nfunc make1() func() {\n\ts := &S{make(chan int)}\n\treturn func() { s.wait() }\n}\n\nfunc Call() { f() }", true},
		{"OnceFunc", c + "var f = sync.OnceFunc(func() { <-c })\n\nfunc Call() { f() }", true},
		{"a name", c + "func wait() { <-c }\n\nvar f = wait\n\nfunc Call() { f() }", true},
		{"a method value", "type S struct{ c chan int }\n\nfunc (s *S) wait() { <-s.c }\n\nvar f = (&S{make(chan int)}).wait\n\nfunc Call() { f() }", true},
		{"a value that init sets", c + "var f func()\n\nfunc init() { f = func() { <-c } }\n\nfunc Call() { f() }", true},
		{"a sync.Map", c + "var m sync.Map\n\nfunc init() { m.Store(1, func() { <-c }) }\n\nfunc Call() { f, _ := m.Load(1); f.(func())() }", true},
		{"a struct", c + "type S struct{ f func() }\n\nvar s = &S{func() { <-c }}\n\nfunc Call() { s.f() }", true},
		{"a list", c + "var l = []any{func() { <-c }}\n\nfunc Call() { l[0].(func())() }", true},
		{"another package", "var f = in.Make()\n\nfunc Call() { f() }", true},
		{"a name of another package", "var f = in.Wait\n\nfunc Call() { f() }", true},
		{"a variable of another package", "func Call() { in.F() }", true},
		{"a channel in a reflect.Value", "var v = reflect.ValueOf(make(chan int))\n\nfunc Call() { v.Recv() }", true},

		{"no wait", "var f = func() int { return 1 }\n\nfunc Call() { f() }", false},
		{"its own wait", "var f = func() { c := make(chan int, 1); c <- 1; <-c }\n\nfunc Call() { f() }", false},
		{"a wait that runs where it is", "var f = func() int { return 1 }\n\nfunc Other() { c := make(chan int, 1); func() { c <- 1 }(); <-c }\n\nfunc Call() { f() }", false},
		{"a wait in a call of the library", "var f = func() int { return 1 }\n\nvar o sync.Once\n\nfunc Other(c chan int) { o.Do(func() { <-c }) }\n\nfunc Call() { f() }", false},
		{"a struct with a context", "type Cmd struct {\n\tctx context.Context\n\tName string\n}\n\nvar visit = func(f func()) { f() }\n\nfunc Name(c *Cmd) { visit(func() { c.Name = \"a\" }) }\n\nfunc Call() { visit(func() {}) }", false},
		{"a name of the library", "var f = strings.ToUpper\n\nfunc Call() { f(\"a\") }", false},
		{"a reflect.Value around a literal", "var f = func(g func() string) string { return g() }\n\nfunc Name(v reflect.Value) string { return f(func() string { return v.String() }) }\n\nfunc Call() { f(func() string { return \"\" }) }", false},
		{"no use of the variable", c + "var F = func() { <-c }\n\nfunc Call() {}", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			src := "package st\n\n"
			for _, path := range []string{"context", "other/in", "reflect", "strings", "sync"} {
				if strings.Contains(tc.code, path[strings.LastIndex(path, "/")+1:]+".") {
					src += "import \"" + path + "\"\n\n"
				}
			}
			_, err := Dir(filepath.Join(writeFiles(t, map[string]string{
				"go.mod":         "module m\n\ngo 1.24\n\nrequire other v0.0.0\n\nreplace other => ./other\n",
				"other/go.mod":   "module other\n\ngo 1.24\n",
				"other/in/in.go": otherWaitModules["other/in/in.go"],
				"other/st/st.go": src + tc.code + "\n",
				"p/p.go":         "package p\n\nimport \"other/st\"\n\ntype G struct{ N int }\n\n//lean:trusted\n//lean:ensures true\nfunc h() { st.Call() }\n\n//lean:requires g != nil\nfunc Same(g *G) bool { x := g.N; h(); return x == g.N }\n",
			}), "p"), Options{})
			if got := err != nil && strings.Contains(err.Error(), "(issue #1556)"); got != tc.bad || !tc.bad && err != nil {
				t.Errorf("error = %v, want an error of issue #1556: %v", err, tc.bad)
			}
		})
	}
}
