package translate

import (
	"strings"
	"testing"
)

// TestOmittedErrorStore has code that go2lean leaves out of the model and that sets a
// package-level variable that is or has an error, and tells if the error can share memory
// with other code: then b[0]++ in G can change last.Error() (issue #1439).
func TestOmittedErrorStore(t *testing.T) {
	const (
		bytes   = "type E struct{ b []byte }\n\nfunc (e E) Error() string { return string(e.b) }\n\n"
		pointer = "type E struct{ n int }\n\nfunc (e *E) Error() string { return strconv.Itoa(e.n) }\n\n"
		slice   = "type E []byte\n\nfunc (e E) Error() string { return string(e) }\n\n"
		text    = "type E string\n\nfunc (e E) Error() string { return string(e) }\n\n"
	)
	for _, tc := range []struct {
		code string
		bad  bool
	}{
		{bytes + "func Set(b []byte) { last = E{b} }", true},
		{bytes + "func Set(b []byte) { last = &E{b} }", true},
		{bytes + "func Set(b []byte) { e := E{b}; last = e }", true},
		{bytes + "func Set(b []byte) { last = error(E{b: b[:1]}) }", true},
		{bytes + "func Set(b []byte) { last = fmt.Errorf(\"a: %w\", E{b}) }", true},
		{bytes + "func Set(b []byte) { last = errors.Join(errors.New(\"a\"), E{b}) }", true},
		{bytes + "func Set(v any) { last = fmt.Errorf(\"a: %w\", v) }", true},
		{bytes + "func Set(errs []error) { last = errors.Join(errs...) }", true},
		{bytes + "func Set(b []byte) { st.err = E{b} }", true},
		{bytes + "func Set(b []byte) { st = state{err: E{b}} }", true},
		{bytes + "func Set(b []byte) { last = mk(b) }\n\nfunc mk(b []byte) error { return E{b} }", true},
		{bytes + "func Set(b []byte) { _, last = two(b) }\n\nfunc two(b []byte) (int, error) { return 0, E{b} }", true},
		{bytes + "func Set(err error) { last = err }", true},
		{bytes + "var Set = func(b []byte) { last = E{b} }", true},
		{pointer + "func Set(e *E) { last = e }", true},
		{pointer + "func Set() *E { e := &E{}; last = e; return e }", true},
		{pointer + "func Set(err error) { last = err }", true},
		{slice + "func Set(b []byte) { last = E(b) }", true},
		{slice + "func Set(err error) { last = err }", true},

		{bytes + "func Set(b []byte) { last = E{slices.Clone(b)} }", false},
		{bytes + "func Set(b []byte) { last = E{[]byte(\"a\")} }", false},
		{bytes + "func Set() { last = nil; st = state{} }", false},
		{bytes + "func Set(s string) { last = errors.New(s) }", false},
		{bytes + "func Set(b []byte) { last = fmt.Errorf(\"a: %s\", b) }", false},
		{pointer + "func Set(n int) { last = &E{n} }", false},
		{pointer + "func Set(b []byte) { last = &E{len(string(b))} }", false},
		{text + "func Set(b []byte) { last = E(string(b)) }", false},
		{text + "func Set(s string) { last = E(s) }", false},
		{text + "func Set(err error) { last = err }", false},
	} {
		src := `package p

import (
	"errors"
	"fmt"
	"slices"
	"strconv"
)

var (
	_ = errors.New
	_ = fmt.Sprint
	_ = slices.Clone[[]byte]
	_ = strconv.Itoa
)

var last error

type state struct {
	n   int
	err error
}

var st state

` + tc.code + `

//lean:may_panic
//lean:ensures true
func Reset() { last = nil; st = state{} }

//lean:requires len(b) == 1
//lean:may_panic
//lean:ensures r
func G(b []byte) (r bool) {
	if last == nil || st.err == nil {
		return true
	}
	x := last.Error()
	b[0]++
	return x == last.Error()
}
`
		_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
		if tc.bad && (err == nil || !strings.Contains(err.Error(), "that is not new")) || !tc.bad && err != nil {
			t.Errorf("%s\n\terror = %v, want an error: %v", tc.code, err, tc.bad)
		}
	}
}
