package translate

import (
	"strings"
	"testing"
)

// TestOmittedGiven has code that go2lean leaves out of the model, that puts new memory in a
// package-level variable, and that gives the memory to other code too. It tells if a function
// of the program can have the memory while the variable has it (issue #1702).
func TestOmittedGiven(t *testing.T) {
	const (
		set  = "func H() { b := make([]byte, 1); println(); "
		err  = "type E struct{ b []byte }\n\nfunc (e E) Error() string { return string(e.b) }\n\nvar last error\n\n//lean:ensures true\nfunc Has() bool { return last != nil }\n\n"
		byX  = "type byX []byte\n\nfunc (x byX) Len() int { return len(x) }\n\nfunc (x byX) Less(i, j int) bool { return x[i] < x[j] }\n\nfunc (x byX) Swap(i, j int) { x[i], x[j] = x[j], x[i] }\n\n"
		wr   = "type wr struct{}\n\nfunc (wr) Write(b []byte) (int, error) { G(b); return len(b), nil }\n\n"
		read = "type rd struct{}\n\nfunc (rd) Read(b []byte) (int, error) { G(b); return len(b), nil }\n\n"
	)
	for _, tc := range []struct {
		code string
		bad  bool
	}{
		{set + "cur = b; G(b) }", true},
		{set + "cur = b; Read(b) }", true}, // Read can write cur
		{set + "cur = b; defer G(b) }", true},
		{set + "defer G(b); cur = b }", true},
		{set + "defer func() { G(b) }(); cur = b }", true},
		{set + "f := func() { G(b) }; cur = b; f() }", true},
		{set + "f := G; cur = b; f(b) }", true},
		{set + "f := func(x []byte) { G(x) }; cur = b; f(b) }", true},
		{set + "cur = b; func(x []byte) { G(x) }(b) }", true},
		{set + "for i := 0; i < 2; i++ { G(b); cur = b } }", true},
		{set + "for range 2 { G(b); cur = b } }", true},
		{"func H() { for b := make([]byte, 1); len(b) < 9; println() { G(b); cur = b } }", true},
		{set + "again: G(b); cur = b; if len(b) > 1 { goto again } }", true},
		{"func H(n int) { b := make([]byte, 1); one: G(b); two: cur = b; n--; if n > 5 { goto one }; if n > 1 { goto two } }", true},
		{"func H(n int) { b := make([]byte, 1); one: n--; if n > 7 { goto two }; G(b); two: cur = b; if n > 5 { goto one } }", true},
		{set + "f := func() { G(b); cur = b }; f(); f() }", true},
		{"func H() { f := func(n int) { b := make([]byte, 1); again: G(b); cur = b; if n > 1 { n--; goto again } }; f(2) }", true},
		{set + "c := b; cur = b; G(c) }", true},
		{set + "c := b; G(c); cur = b }", true}, // only the variable itself is followed in order
		{set + "c := b[:1]; cur = b; G(c) }", true},
		{set + "c := [][]byte{b}; cur = b; G(c[0]) }", true},
		{set + "cur = b[:1]; G(b) }", true},
		{set + "cur = append(b, 1)[:1]; G(b) }", true},
		{set + "cur = []byte(b); G(b) }", true},
		{set + "st = state{b: b}; G(b) }", true},
		{set + "st.b = b; G(b) }", true},
		{set + "cur = b; each(func() { G(b) }) }\n\nfunc each(f func()) { f() }", true},
		{set + "cur = b; slices.SortFunc(b, func(x, y byte) int { return int(x) - int(y) }) }", true},
		{"type S []byte\n\nfunc (s S) String() string { cur[0]++; return string(s) }\n\n" + set + "s := S(b); cur = s; println(fmt.Sprint(s)) }", true},
		{"type S []byte\n\nfunc (s S) String() string { cur[0]++; return string(s) }\n\n" + set + "s := S(b); cur = s; println(fmt.Sprint(any(s))) }", true},
		{byX + set + "cur = b; sort.Sort(byX(b)) }", true},
		{wr + set + "cur = b; wr{}.Write(b) }", true},
		{wr + set + "var w io.Writer = wr{}; cur = b; w.Write(b) }", true},
		{read + set + "cur = b; io.ReadFull(rd{}, b) }", true},
		{read + set + "var r io.Reader = rd{}; cur = b; io.ReadFull(r, b) }", true},
		{read + set + "r := bufio.NewReader(rd{}); cur = b; r.Read(b) }", true},
		{"func H() { b := map[int]int{}; println(); tab = b; M(b) }", true},
		{"var H = func() { b := make([]byte, 1); cur = b; G(b) }", true},
		{err + set + "last = E{b}; G(b) }", true},

		{set + "cur = b }", false},
		{set + "G(b); cur = b }", false},
		{set + "G(b); G(b); cur = b[:1] }", false},
		{set + "if G(b) { cur = b } }", false},
		{set + "for i := range b { G(b[i:]) }; cur = b }", false},
		{"func H() { for range 2 { b := make([]byte, 1); G(b); cur = b } }", false},
		{set + "cur = b; b[0] = 1 }", false},
		{set + "cur = b; println(len(b), b[0], string(b)) }", false},
		{set + "cur = b; N(len(b)) }", false},
		{set + "cur = b; copy(b, \"a\") }", false},
		{set + "cur = b; slices.Sort(b) }", false},
		{set + "cur = b; hex.Encode(b, []byte{1}) }", false},
		{set + "cur = slices.Clone(b); G(b) }", false},
		{"func H() { b := map[int]int{}; println(); M(b); tab = b }", false},
	} {
		src := `package p

import (
	"bufio"
	"encoding/hex"
	"fmt"
	"io"
	"slices"
	"sort"
)

var (
	_ = bufio.NewReader
	_ = fmt.Sprint
	_ = hex.Encode
	_ = io.ReadFull
	_ = slices.Clone[[]byte]
	_ = sort.Sort
)

type state struct {
	b []byte
	n int
}

var cur []byte

var st state

var tab map[int]int

//lean:may_panic
//lean:ensures true
func Reset() { cur = nil; st = state{}; tab = nil }

//lean:may_panic
//lean:ensures true
func G(b []byte) bool {
	b[0]++
	return len(cur) == len(st.b)
}

//lean:may_panic
//lean:ensures true
func Read(b []byte) byte { cur[0]++; return b[0] }

//lean:ensures true
func N(n int) int { return n }

//lean:may_panic
//lean:ensures true
func M(m map[int]int) int { m[1]++; return len(tab) }

` + tc.code + "\n"
		_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
		if tc.bad && (err == nil || !strings.Contains(err.Error(), "that is not new")) || !tc.bad && err != nil {
			t.Errorf("%s\n\terror = %v, want an error: %v", tc.code, err, tc.bad)
		}
	}
}
