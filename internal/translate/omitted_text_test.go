package translate

import (
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"testing"
)

// TestOmittedText has code that go2lean leaves out of the model and that makes a string with
// unsafe. It tells if a package-level variable can get a string that shares memory with a
// slice of other code (issue #1535).
func TestOmittedText(t *testing.T) {
	const (
		b2s  = "func b2s(b []byte) string { return unsafe.String(&b[0], len(b)) }\n\n"
		asm  = "func text(b []byte) string\n\n"
		put  = "//lean:ensures true\nfunc put(s string) { last = s }\n\n"
		errs = "type E struct{ s string }\n\nfunc (e E) Error() string { return e.s }\n\nvar bad error\n\n//lean:ensures true\nfunc Bad() bool { bad = nil; return true }\n\n"
		ptr  = "type E struct{ p unsafe.Pointer }\n\nfunc (e E) Error() string { return \"\" }\n\nvar bad error\n\n//lean:ensures true\nfunc Bad() bool { bad = nil; return true }\n\n"
		own  = "b := make([]byte, 3); println(); "
	)
	for _, tc := range []struct {
		code string
		bad  bool
	}{
		{"func Set(b []byte) { last = unsafe.String(&b[0], len(b)) }", true},
		{"func Set(b []byte) { last = unsafe.String(unsafe.SliceData(b), len(b)) }", true},
		{"func Set(b []byte) { last = *(*string)(unsafe.Pointer(&b)) }", true},
		{"func Set(b []byte) { p := unsafe.Pointer(&b); q := (*string)(p); last = *q }", true},
		{"func Set(b []byte) { s := unsafe.String(&b[0], len(b)); last = s[:1] }", true},
		{"func Set(b []byte) { last = strings.TrimSpace(unsafe.String(&b[0], len(b))) }", true},
		{"func Set(b []byte) { st.s = unsafe.String(&b[0], len(b)) }", true},
		{"func Set(b []byte) { st = state{s: unsafe.String(&b[0], len(b))} }", true},
		{"func Set(b []byte) { _, last = 1, unsafe.String(&b[0], len(b)) }", true},
		{"func Set(b []byte) { x := &state{}; x.s = unsafe.String(&b[0], len(b)); last = x.s }", true},
		{"func Set(b []byte) { var s string; h := (*reflect.StringHeader)(unsafe.Pointer(&s)); h.Data = uintptr(unsafe.Pointer(&b[0])); h.Len = 1; last = s }", true},
		{"func Set(b []byte) { last = reflect.NewAt(reflect.TypeFor[string](), unsafe.Pointer(&b)).Elem().String() }", true},
		{"var Set = func(b []byte) { last = unsafe.String(&b[0], len(b)) }", true},
		{b2s + "func Set(b []byte) { last = b2s(b) }", true},
		{b2s + "func more(b []byte) string { return b2s(b) + \"\" }\n\nfunc Set(b []byte) { last = more(b) }", true},
		{b2s + "func Set(b []byte) { f := b2s; last = f(b) }", true},
		{b2s + "var Set = func(b []byte) { last = b2s(b) }", true},
		{"type c struct{}\n\nfunc (c) text(b []byte) string { return unsafe.String(&b[0], len(b)) }\n\ntype texter interface{ text([]byte) string }\n\nfunc Set(x texter, b []byte) { last = x.text(b) }", true},
		{put + "func Set(b []byte) { put(unsafe.String(&b[0], len(b))) }", true},
		{put + "func Set(b []byte) { defer put(unsafe.String(&b[0], len(b))) }", true},
		{put + "func Set(b []byte) { f := put; f(unsafe.String(&b[0], len(b))) }", true},
		{put + "func by(s string) { println(); put(s) }\n\nfunc Set(b []byte) { by(unsafe.String(&b[0], len(b))) }", true},
		{put + "func by(n int, s string) { if n > 0 { by(n-1, s) } else { put(s) } }\n\nfunc Set(b []byte) { by(2, unsafe.String(&b[0], len(b))) }", true},
		{errs + "func Set(b []byte) { bad = E{unsafe.String(&b[0], len(b))} }", true},
		{errs + "func Set(b []byte) { bad = errors.New(unsafe.String(&b[0], len(b))) }", true},
		{ptr + "func Set(b []byte) { bad = E{unsafe.Pointer(&b[0])} }", true},
		{"func Set() []byte { " + own + "last = unsafe.String(&b[0], len(b)); return b }", true},
		{"func Set() bool { " + own + "last = unsafe.String(&b[0], len(b)); return G(b) }", true},
		{"func Set() bool { var b [3]byte; println(); last = unsafe.String(&b[0], len(b)); return G(b[:]) }", true},

		{"func Set(b []byte) { c := make(chan string, 1); c <- unsafe.String(&b[0], 1); last = <-c }", true},
		{"func Set(b []byte) { f := func() string { return unsafe.String(&b[0], 1) }; last = f() }", true},
		{"func conv[T any](b []byte) T { return *(*T)(unsafe.Pointer(&b)) }\n\nfunc Set(b []byte) { last = conv[string](b) }", true},
		{"func Text(b []byte) (s string) { defer func() { last = s }(); return unsafe.String(&b[0], 1) }", true},
		{"func init() { b := []byte{1}; last = unsafe.String(&b[0], 1); keep = b }\n\nvar keep []byte\n\n//lean:ensures true\nfunc Drop() { keep = nil }", true},

		// A function with no body can be in assembly (issue #1790).
		{asm + "func Set(b []byte) { last = text(b) }", true},
		{asm + "func more(b []byte) string { return text(b) }\n\nfunc Set(b []byte) { last = more(b) }", true},
		{asm + "func Set(b []byte) { f := text; last = f(b) }", true},
		{"func text(b []byte) state\n\nfunc Set(b []byte) { last = text(b).s }", true},
		{"func (x *state) fill(b []byte)\n\nfunc Set(b []byte) { var x state; x.fill(b); last = x.s }", true},
		{"func fill(s *string, b []byte)\n\nfunc Set(b []byte) { f := fill; var s string; f(&s, b); last = s }", true},
		{"func fill(s unsafe.Pointer, b []byte)\n\nfunc Set(b []byte) { var s string; fill(unsafe.Pointer(&s), b); last = s }", true},
		{"//lean:trusted\n//lean:requires s != nil\nfunc fill(s *string, b []byte)\n\nfunc Set(b []byte) { var s string; fill(&s, b); last = s }", true},
		{asm + "var impl = text\n\nfunc Set(b []byte) { last = impl(b) }", true},
		{"func fill(s *string, b []byte)\n\nvar impl = fill\n\nfunc Set(b []byte) { var s string; impl(&s, b); last = s }", true},
		{"func fill(s *string, b []byte)\n\nvar tab = []func(*string, []byte){fill}\n\nfunc Set(b []byte) { var s string; tab[0](&s, b); last = s }", true},
		{"type c struct{}\n\nfunc (c) fill(s *string, b []byte)\n\ntype filler interface{ fill(*string, []byte) }\n\nfunc Set(x filler, b []byte) { var s string; x.fill(&s, b); last = s }", true},
		{"func size(b []byte) int\n\nvar impl = size\n\nfunc Set(b []byte) { last = string(b[:impl(b)]) }", false},
		{asm + "func Set(b []byte) { last = strings.Clone(text(b)); println(len(text(b))) }", false},
		{"func size(b []byte) int\n\nfunc Set(b []byte) { last = string(b[:size(b)]) }", false},
		{"func sum(x *[8]byte, b []byte)\n\nfunc Set(b []byte) { var x [8]byte; sum(&x, b); last = string(x[:]) }", false},
		{"func move(p, q unsafe.Pointer)\n\nfunc Set(b []byte) { x := make([]byte, 4); move(unsafe.Pointer(&x[0]), unsafe.Pointer(&b[0])); last = string(x) }", false},

		{"func Set(b []byte) { last = string(b); println(unsafe.String(&b[0], len(b))) }", false},
		{"func Set(b []byte) { last = strings.Clone(unsafe.String(&b[0], len(b))) }", false},
		{"func Set(b []byte) { n, _ := strconv.Atoi(unsafe.String(&b[0], len(b))); last = strconv.Itoa(n) }", false},
		{"func Set() { " + own + "last = unsafe.String(&b[0], len(b)) }", false},
		{"func Set() { " + own + "copy(b, \"abc\"); last = *(*string)(unsafe.Pointer(&b)) }", false},
		{"func text() string { " + own + "b[0] = 'a'; return unsafe.String(unsafe.SliceData(b), len(b)) }\n\nfunc Set() { last = text() }", false},
		{b2s + "func Set(b []byte) { println(b2s(b)); last = \"a\" }", false},
		{b2s + "func size(s string) int { return len(s) }\n\nfunc Set(b []byte) { println(size(b2s(b))); last = \"a\" }", false},
		{b2s + "func Set(m map[string]int, b []byte) int { last = \"\"; return m[b2s(b)] }", false},
		{"func s2b(s string) []byte { return unsafe.Slice(unsafe.StringData(s), len(s)) }\n\nfunc Set(s string) { println(len(s2b(s))); last = s }", false},
		{"func s2b(s string) []byte { return *(*[]byte)(unsafe.Pointer(&s)) }\n\nfunc Set(s string) { println(len(s2b(s))); last = s }", false},
		{"func Set(f float64) { println(*(*uint64)(unsafe.Pointer(&f))); last = \"a\" }", false},
		{"type node struct{ s string }\n\nfunc Set(p *node) { q := (*node)(unsafe.Pointer(p)); last = q.s }", false},
		{errs + "func Set(b []byte) { bad = E{string(b)} }", false},
		{ptr + "func Set() { bad = E{nil} }", false},
	} {
		src := `package p

import (
	"errors"
	"reflect"
	"strconv"
	"strings"
	"unsafe"
)

var (
	_ = errors.New
	_ = reflect.NewAt
	_ = strconv.Itoa
	_ = strings.Clone
	_ unsafe.Pointer
)

type state struct {
	s string
	n int
}

var last string

var st state

//lean:may_panic
//lean:ensures true
func Reset() { last = ""; st = state{} }

//lean:requires len(b) == 1
//lean:may_panic
//lean:ensures r
func G(b []byte) (r bool) {
	if len(last) == 0 || len(st.s) == 0 {
		return true
	}
	x := last[0]
	b[0]++
	return x == last[0]
}

` + tc.code + "\n"
		_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
		if tc.bad && (err == nil || !strings.Contains(err.Error(), "issue #1535") && !strings.Contains(err.Error(), "that is not new")) || !tc.bad && err != nil {
			t.Errorf("%s\n\terror = %v, want an error: %v", tc.code, err, tc.bad)
		}
	}
}

// TestOmittedTextDep has a package that makes such a string and gives it to this one, directly or
// after it lost it.
func TestOmittedTextDep(t *testing.T) {
	const dep = `package dep

import "unsafe"

func B2s(b []byte) string { return unsafe.String(&b[0], len(b)) }

func Text(b []byte) string { return string(b) }
`
	const lost = `package dep

import "unsafe"

type B struct{ s string }

func (x *B) Set(b []byte) { x.s = unsafe.String(&b[0], len(b)) }

//lean:requires x != nil
func (x *B) Get() string { return x.s }

type T struct{ S string }

func (x *T) Fill(b []byte) { x.S = unsafe.String(&b[0], len(b)) }

var Cur string

func Put(b []byte) { Cur = unsafe.String(&b[0], len(b)) }

func Ch(b []byte) chan string { c := make(chan string, 1); c <- unsafe.String(&b[0], len(b)); return c }

func Clo(b []byte) func() string { return func() string { return unsafe.String(&b[0], len(b)) } }

func Out(p *string, b []byte) { *p = unsafe.String(&b[0], len(b)) }

func With(b []byte, f func(string)) { f(unsafe.String(&b[0], len(b))) }

var F = func(b []byte) string { return unsafe.String(&b[0], len(b)) }

func Size(b []byte) int { return len(b) }

func Pan(b []byte) { panic(unsafe.String(&b[0], len(b))) }
`
	const asm = "package dep\n\nfunc Text(b []byte) string\n\nfunc Size(b []byte) int\n"
	const asmVar = "package dep\n\nfunc text(b []byte) string\n\nvar Text = text\n"
	const asmOut = "package dep\n\nfunc Out(p *string, b []byte)\n\nfunc Size(b []byte) int\n"
	// Types that the checked package does not name (issue #1794).
	const hid = `package dep

import "unsafe"

func str(b []byte) string { return unsafe.String(&b[0], len(b)) }

type R interface{ Get([]byte) string }

type r struct{}

func (r) Get(b []byte) string { return str(b) }

func (r) Size(b []byte) int { return len(str(b)) }

func (r) String() string { return "r" }

var D R = r{}

var Any any = r{}

type S interface{ Size([]byte) int }

var Sizer S = r{}
`
	const out = `package dep

import "unsafe"

type T struct{}

func (T) Get(s *string, b []byte) { *s = unsafe.String(&b[0], len(b)) }

func (T) Each(b []byte, f func(string)) { f(unsafe.String(&b[0], len(b))) }

func (T) Size(b []byte) int { return len(b) }

type w struct{ s string }

func (x *w) Write(b []byte) (int, error) { x.s = unsafe.String(&b[0], len(b)); return len(b), nil }

func (x *w) String() string { return x.s }

func New() interface{ Write([]byte) (int, error) } { return &w{} }
`
	const hidAsm = "package dep\n\ntype R interface{ Get([]byte) string }\n\ntype r struct{}\n\nfunc (r) Get(b []byte) string\n\nvar D R = r{}\n"
	const outAsm = "package dep\n\ntype T struct{}\n\nfunc (T) Get(s *string, b []byte)\n\nfunc (T) Size(b []byte) int { return 1 }\n"
	const mid = "package mid\n\nimport \"m/dep\"\n\ntype M struct{ *dep.B }\n\nvar keep string\n\nfunc Text(b []byte) string { x := &dep.B{}; x.Set(b); return x.Get() }\n"
	const far = "package far\n\nimport \"m/dep\"\n\nfunc Pan(b []byte) { dep.Pan(b) }\n"
	for _, tc := range []struct {
		dep, set string
		bad      bool
	}{
		{dep, "last = dep.B2s(b)", true},
		{dep, "last = dep.Text(b)", false},
		{lost, "x := &dep.B{}; x.Set(b); last = x.Get()", true},
		{lost, "var x dep.T; x.Fill(b); last = x.S", true},
		{lost, "last = <-dep.Ch(b)", true},
		{lost, "last = dep.Clo(b)()", true},
		{lost, "dep.Put(b); last = dep.Cur", true},
		{lost, "var s string; dep.Out(&s, b); last = s", true},
		{lost, "dep.With(b, func(s string) { last = s })", true},
		{lost, "last = dep.F(b)", true},
		{lost, "last = mid.Text(b)", true},
		{lost, "x := &dep.B{}; x.Set(b); var g getter = x; last = g.Get()", true},
		{lost, "x := mid.M{&dep.B{}}; x.Set(b); last = x.Get()", true},
		{lost, "defer func() { last = recover().(string) }(); dep.Pan(b)", true},
		{lost, "defer func() { last = recover().(string) }(); far.Pan(b)", true},
		{lost, "defer get(); dep.Pan(b) }\n\nfunc get() { last, _ = recover().(string)", true},
		{dep, "defer func() { recover() }(); last = dep.Text(b)", false},
		{lost, "} // a function literal of a variable\n\nvar Lit = func(b []byte) { dep.Put(b); last = dep.Cur", true},
		{lost, "println(dep.Size(b)); last = string(b)", false},
		{lost, "last = string(b)", false},
		{asm, "last = dep.Text(b)", true},
		{asm, "last = string(b[:dep.Size(b)])", false},
		{asmVar, "last = dep.Text(b)", true},
		{asmVar, "last = string(b)", false},
		{asmOut, "var s string; dep.Out(&s, b); last = s", true},
		{asmOut, "last = string(b[:dep.Size(b)])", false},

		{hid, "last = dep.D.Get(b)", true},
		{hid, "last = dep.Any.(interface{ Get([]byte) string }).Get(b)", true},
		{hid, "f := dep.D.Get; last = f(b)", true},
		{hid, "last = via(dep.D, b) }\n\nfunc via[X interface{ Get([]byte) string }](x X, b []byte) string { return x.Get(b)", true},
		{hid, "last = reflect.ValueOf(dep.Any).MethodByName(\"Get\").Call([]reflect.Value{reflect.ValueOf(b)})[0].String()", true},
		{hid, "last = reflect.TypeOf(dep.Any).Method(0).Func.Call([]reflect.Value{reflect.ValueOf(dep.Any), reflect.ValueOf(b)})[0].String()", true},
		{hid, "last = strings.Clone(dep.D.Get(b))", false},
		{hid, "last = string(b[:dep.Sizer.Size(b)])", false},
		{hid, "last = dep.Any.(interface{ String() string }).String()", false},
		{hid, "for _, m := range reflect.ValueOf(dep.Any).Methods() { last = m.Call([]reflect.Value{reflect.ValueOf(b)})[0].String() }", true},
		{hid, "for m := range reflect.TypeOf(dep.Any).Methods() { last = m.Func.Call([]reflect.Value{reflect.ValueOf(dep.Any), reflect.ValueOf(b)})[0].String() }", true},
		{out, "var s string; for _, m := range reflect.ValueOf(dep.T{}).Methods() { m.Call([]reflect.Value{reflect.ValueOf(&s), reflect.ValueOf(b)}) }; last = s", true},
		{out, "var s string; var i interface{ Get(*string, []byte) } = dep.T{}; i.Get(&s, b); last = s", true},
		{out, "var i interface{ Each([]byte, func(string)) } = dep.T{}; i.Each(b, func(s string) { last = s })", true},
		{out, "x := dep.New(); x.Write(b); last = x.(interface{ String() string }).String()", true},
		{out, "var s string; reflect.ValueOf(dep.T{}).Method(1).Call([]reflect.Value{reflect.ValueOf(&s), reflect.ValueOf(b)}); last = s", true},
		{out, "var _ dep.T; last = name(own{}) }\n\ntype own struct{}\n\nfunc (own) Name() string { return \"a\" }\n\nfunc name(x interface{ Name() string }) string { println(); return x.Name()", false},
		{out, "var i interface{ Size([]byte) int } = dep.T{}; last = string(b[:i.Size(b)])", false},
		{hidAsm, "last = dep.D.Get(b)", true},
		{outAsm, "var s string; var i interface{ Get(*string, []byte) } = dep.T{}; i.Get(&s, b); last = s", true},
		{outAsm, "var i interface{ Size([]byte) int } = dep.T{}; last = string(b[:i.Size(b)])", false},
	} {
		if _, ok := reflect.TypeFor[reflect.Value]().MethodByName("Methods"); !ok && strings.Contains(tc.set, ".Methods()") {
			continue // an older Go
		}
		src := "package p\n\n"
		for _, path := range []string{"dep", "mid", "far"} {
			if strings.Contains(tc.set, path+".") {
				src += "import \"m/" + path + "\"\n\n"
			}
		}
		for _, path := range []string{"reflect", "strings"} {
			if strings.Contains(tc.set, path+".") {
				src += "import \"" + path + "\"\n\n"
			}
		}
		src += "type getter interface{ Get() string }\n\nvar last string\n\nfunc Set(b []byte) { println(); " + tc.set + " }\n\n//lean:ensures true\nfunc Reset() { last = \"\" }\n"
		files := map[string]string{"go.mod": "module m\n\ngo 1.24\n", "dep/d.go": tc.dep, "p/p.go": src}
		if tc.dep == lost {
			files["mid/m.go"], files["far/f.go"] = mid, far
		}
		if slices.Contains([]string{asm, asmOut, asmVar, hidAsm, outAsm}, tc.dep) {
			files["dep/d.s"] = "// Go accepts a function with no body in a package with an assembly file.\n"
		}
		_, err := Dir(filepath.Join(writeFiles(t, files), "p"), Options{})
		if tc.bad != (err != nil && strings.Contains(err.Error(), "issue #1535")) || !tc.bad && err != nil {
			t.Errorf("%s: error = %v, want an error: %v", tc.set, err, tc.bad)
		}
	}
}

// TestOmittedTextModule has the type that only an interface names in another module, and the panic
// with such a string (issue #1794).
func TestOmittedTextModule(t *testing.T) {
	const lib = `package lib

import "unsafe"

type r struct{}

func (r) Get(b []byte) string { return unsafe.String(&b[0], len(b)) }

func (r) Size(b []byte) int { return len(b) }

var D interface{ Size([]byte) int } = r{}

func Size(b []byte) int { return len(b) }

func Pan(b []byte) { panic(unsafe.String(&b[0], len(b))) }
`
	for _, tc := range []struct {
		set string
		bad bool
	}{
		{"last = lib.D.(interface{ Get([]byte) string }).Get(b)", true},
		{"defer func() { last = recover().(string) }(); lib.Pan(b)", true},
		{"last = string(b[:lib.Size(b)])", false},
	} {
		dir := writeFiles(t, map[string]string{
			"go.mod":     "module example.com/m\n\ngo 1.24\n\nrequire example.com/lib v0.0.0\n\nreplace example.com/lib => ./lib\n",
			"lib/go.mod": "module example.com/lib\n\ngo 1.24\n",
			"lib/l.go":   lib,
			"p/p.go":     "package p\n\nimport \"example.com/lib\"\n\nvar last string\n\nfunc Set(b []byte) { println(); " + tc.set + " }\n\n//lean:ensures true\nfunc Reset() { last = \"\" }\n",
		})
		_, err := Dir(filepath.Join(dir, "p"), Options{})
		if tc.bad != (err != nil && strings.Contains(err.Error(), "issue #1535")) || !tc.bad && err != nil {
			t.Errorf("%s: error = %v, want an error: %v", tc.set, err, tc.bad)
		}
	}
}
