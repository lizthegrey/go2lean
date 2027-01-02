package translate

import (
	"strings"
	"testing"
)

// TestNilCallback: a call with nil for a callback has a callee without the code for one, if the code
// gives the callback another value only there (issue #1935).
func TestNilCallback(t *testing.T) {
	const head = `package p

type C struct {
	n  int
	in func(int)
}

func (c *C) add(k int) { c.n += k }

func (c C) get(k int) { _ = c.n + k }

//lean:ensures n == n
func New(n int) *C { return With(n, nil) }
`
	for _, tt := range []struct {
		name, code, want, err string
	}{
		{"branch", `func With(n int, f func(int)) *C { c := &C{n: n}; if f != nil { f = c.add }; c.in = f; return c }`, "WithNil", ""},
		{"nil first", `func With(n int, f func(int)) *C { c := &C{n: n}; if (nil != f) { (f) = (c.add) }; c.in = f; return c }`, "WithNil", ""},
		{"two branches", `func With(n int, f func(int)) *C { c := &C{n: n}; if f != nil { c.n++ }; if n > 1 { if f != nil { f = c.add } }; c.in = f; return c }`, "WithNil", ""},
		{"no other use", `func With(n int, f func(int)) *C { c := &C{n: n}; if f != nil { f = c.add; f(1) }; return c }`, "WithNil", ""},
		{"name taken", `func With(n int, f func(int)) *C { c := &C{n: n}; if f != nil { f = c.add }; c.in = f; return c }; func WithNil() {}`, "WithNil2", ""},
		{"one type for two", `func With2(n int, f, g func(int)) *C { c := &C{n: n}; if f != nil { f = c.add }; c.in = f; if g != nil { c.in = g }; return c }; func With(n int, f func(int)) *C { return With2(n, nil, f) }`, "With2Nil", ""},
		{"two of them", `func With(n int, f func(int)) *C { return With2(n, nil, nil) }; func With2(n int, f, g func(int)) *C { c := &C{n: n}; if f != nil { f = c.add }; if g != nil { g = c.add }; c.in = f; return c }`, "", "pointer receiver"},
		{"value receiver", `func With(n int, f func(int)) *C { c := C{n: n}; if f != nil { f = c.get }; return &C{n: c.n, in: f} }`, "", ""},
		{"no method value", `func With(n int, f func(int)) *C { c := &C{n: n}; if f != nil { c.in = f }; return c }`, "", ""},
		{"label", `func With(n int, f func(int)) *C { c := &C{n: n}; if n > 1 { goto end }; if f != nil { f = c.add }; c.in = f; end: return c }`, "WithNil", ""},
		{"another variable", `func With(n int, f func(int)) *C { c := &C{n: n}; var g func(int); if f != nil { g = c.add }; c.in = g; return c }`, "", "pointer receiver"},
		{"range key", `func With(n int, f func(int)) *C { c := &C{n: n}; fs := make(chan func(int), 1); close(fs); for f = range fs {}; if f != nil { f = c.add }; c.in = f; return c }`, "", "pointer receiver"},
		{"other value", `func With(n int, f any) *C { c := &C{n: n}; if f != 3 { f = c.add; c.n++ }; if f != nil { f = c.add }; return c }`, "", "comparison of two interface values"},
		{"not nil", `func With(n int, f func(int)) *C { c := &C{n: n}; if f != nil { f = c.add }; c.in = f; return c }; ` + "\n//lean:ensures result == result\nfunc Other() int { return With(1, func(int) {}).n }", "", "pointer receiver"},
		{"two results", `func With(n int, f func(int)) *C { c := &C{n: n}; if f != nil { f = c.add }; c.in = f; return c }; func two() (int, func(int)) { return 1, nil }; ` + "\n//lean:ensures result == result\nfunc Other() int { return With(two()).n }", "", "pointer receiver"},
		{"assigned outside", `func With(n int, f func(int)) *C { c := &C{n: n}; if n > 0 { f = func(int) {} }; if f != nil { f = c.add }; c.in = f; return c }`, "", "pointer receiver"},
		{"address", `func set(p *func(int)) { *p = func(int) {} }; func With(n int, f func(int)) *C { c := &C{n: n}; set(&f); if f != nil { f = c.add }; c.in = f; return c }`, "", "pointer receiver"},
		{"range", `func With(n int, f func(int)) *C { c := &C{n: n}; for _, f = range []func(int){func(int) {}} {}; if f != nil { f = c.add }; c.in = f; return c }`, "", "pointer receiver"},
		{"else", `func With(n int, f func(int)) *C { c := &C{n: n}; if f != nil { f = c.add } else { c.n = 7 }; c.in = f; return c }`, "", "pointer receiver"},
		{"init", `func With(n int, f func(int)) *C { c := &C{n: n}; if c.n++; f != nil { f = c.add }; c.in = f; return c }`, "", "pointer receiver"},
		{"other condition", `func With(n int, f func(int)) *C { c := &C{n: n}; if f == nil { f = c.add }; c.in = f; return c }`, "", "pointer receiver"},
		{"and", `func With(n int, f func(int)) *C { c := &C{n: n}; if f != nil && n > 1 { f = c.add }; c.in = f; return c }`, "", "pointer receiver"},
		{"shadowed", `func With(n int, f func(int)) *C { c := &C{n: n}; { f := func(int) {}; if f != nil { f = c.add }; c.in = f }; return c }`, "", "pointer receiver"},
		{"contract", "//lean:requires n > 0\nfunc With(n int, f func(int)) *C { c := &C{n: n}; if f != nil { f = c.add }; c.in = f; return c }", "", "pointer receiver"},
		{"trusted", "//lean:trusted\nfunc With(n int, f func(int)) *C { c := &C{n: n}; if f != nil { f = c.add; f(1) }; return c }", "", "//lean:trusted function With can give"},
		{"variadic", `func With(n int, f func(int)) *C { return With3(n, nil, 1) }; func With3(n int, f func(int), o ...int) *C { c := &C{n: n}; if f != nil { f = c.add }; c.in = f; return c }`, "", "pointer receiver"},
		{"line directive", "//line other.go:7\nfunc With(n int, f func(int)) *C { c := &C{n: n}; if f != nil { f = c.add }; c.in = f; return c }", "", "pointer receiver"},
		{"only the branch uses a local", `func With(n int, f func(int)) *C { c := &C{n: n}; k := 1; if f != nil { f = c.add; f(k) }; c.in = f; return c }`, "", "pointer receiver"},
	} {
		t.Run(tt.name, func(t *testing.T) {
			res, err := Sources(map[string][]byte{"p.go": []byte(head + tt.code + "\n")}, Options{})
			if tt.err != "" {
				if err == nil || !strings.Contains(err.Error(), tt.err) {
					t.Fatalf("the error is %v, want %q", err, tt.err)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			got := ""
			for _, f := range res.Funcs {
				if f.NilCopy != "" {
					got += f.Name
					if line := f.Pos.Line; line != 14 {
						t.Errorf("%s is at line %d, want the line of its original, 14", f.Name, line)
					}
				}
			}
			if got != tt.want {
				t.Errorf("the copy is %q, want %q", got, tt.want)
			}
		})
	}
}
