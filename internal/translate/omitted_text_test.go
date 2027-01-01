package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestOmittedText has code that go2lean leaves out of the model and that makes a string with
// unsafe. It tells if a package-level variable can get a string that shares memory with a
// slice of other code (issue #1535).
func TestOmittedText(t *testing.T) {
	const (
		b2s  = "func b2s(b []byte) string { return unsafe.String(&b[0], len(b)) }\n\n"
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
	} {
		src := "package p\n\n"
		for _, path := range []string{"dep", "mid", "far"} {
			if strings.Contains(tc.set, path+".") {
				src += "import \"m/" + path + "\"\n\n"
			}
		}
		src += "type getter interface{ Get() string }\n\nvar last string\n\nfunc Set(b []byte) { println(); " + tc.set + " }\n\n//lean:ensures true\nfunc Reset() { last = \"\" }\n"
		files := map[string]string{"go.mod": "module m\n\ngo 1.24\n", "dep/d.go": tc.dep, "p/p.go": src}
		if tc.dep == lost {
			files["mid/m.go"], files["far/f.go"] = mid, far
		}
		_, err := Dir(filepath.Join(writeFiles(t, files), "p"), Options{})
		if tc.bad != (err != nil && strings.Contains(err.Error(), "issue #1535")) || !tc.bad && err != nil {
			t.Errorf("%s: error = %v, want an error: %v", tc.set, err, tc.bad)
		}
	}
}
