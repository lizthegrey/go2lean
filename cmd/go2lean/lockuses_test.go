package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

const lockUsesBase = `package m

import (
	"example.com/m/sub"
	. "example.com/m/dot"
	other "example.com/m/sub2"
)

//lean:def x = 1 ∧ deep x
//lean:def   ∨ x = lim
func good(x int) bool { return x == 1 }

//lean:def x < 9
func deep(x int) bool { return x < 9 }

//lean:def n.v = 1
func (n *Node) ok() bool { return n.v == 1 }

type Node struct{ v int }

const lim = 5

const (
	a = 1 << iota
	b // the second
)

const K = b + sub.Q

const text = "a  b"

type small int8

const ones = ^small(0)

var limit = 7

type size struct{ n int }

var first size

var pair, other2 = two()

func two() (int, int) { return 1, 2 }

const unused = 1

//lean:ensures good(result)
func F(y int) int { return 1 }

//lean:ensures result < K
func G() int { return 1 }

//lean:ensures n == nil || n.ok()
func H(n *Node) {}

//lean:ensures result != text && result != "c  d"
func T() string { return "" }

//lean:ensures result <= other.W
func W() int { return 1 }

//lean:ensures result != int(ones) && result < limit
func O() int { return 1 }

//lean:ensures result == first.n && result != pair
func V() int { return 0 }

//lean:ensures result == unused
func P(unused int) int { return unused }

//lean:trusted unused it's
func R() {}

//lean:ensures result <= sub.v
func S(sub *Node) int { return 0 }

//lean:ensures result != "\"  x"
func E() string { return "" }

const raw = ` + "`a\nb`" + `

//lean:ensures result != raw
func X() string { return "" }

type pairT struct {
	n
	m
}

type m struct{ k int }

type n struct{ k int }

const zero = len([1]pairT{})

//lean:ensures result <= zero
func Z() int { return 0 }

//lean:def ∃ q : Node, q.v = 1 ∧ (n.ok)
func (n *Node) twice() bool { return true }

//lean:ensures n.twice()
func D(n *Node) {}

//lean:def m.one one ∧ sub.Ok one ∧ x < dot.Lim.toInt ∧ x.Isit ∧ far.Through x
func names(one int) bool { return true }

//lean:def x = 11
func one(x int) bool { return true }

//lean:ensures names(result)
func N() int { return 1 }

//lean:def x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ x = x ∧ z = z
func long() bool { return true }

//lean:ensures long()
func Long() {}

func C(lim int) int {
	return lim
}

//lean:callee requires C unused > 0
func Callee(unused int) int { return C(1) }

//lean:ensures result <= dotted
func Dot() int { return 1 }

func L() int {
	const in = 3
	//lean:ensures result < in
	f := func() int { return 1 }
	return f()
}
`

// TestLockUses changes a definition that a contract names, and not the contract (issue #2032).
func TestLockUses(t *testing.T) {
	const far = "package far\n\n//lean:def x = 12\nfunc Deep(x int) bool { return true }\n\n//lean:def x = 16\nfunc Through(x int) bool { return true }\n"
	const dot = "package dot\n\nconst dotted = 1\n\nvar Lim = 14\n\ntype D int\n\n//lean:def x = 13\nfunc (x D) Isit() bool { return true }\n"
	const sub, sub2 = "package sub\n\nimport \"example.com/m/far\"\n\n//lean:def Deep x\nfunc Ok(x int) bool { return true }\n\nconst Q = 2\n\nconst W = 3\n\nconst v = 1\n", "package sub2\n\nconst W = 2\n\nconst Q = 4\n"
	for _, tc := range []struct {
		name, from, to string
		fails          []string // a part of each failure
	}{
		{"nothing", "", "", nil},
		{"a def", "x = 1 ∧", "x = x ∧", []string{`F differs from the lock: a definition that the contract uses changed, so the same text can mean less (- def good func good(x int) bool := x = 1 ∧ deep x\n  ∨ x = lim; + def good func`}},
		{"the layout of a def", "  ∨ x", " ∨ x", []string{"F differs"}},
		{"the parameters of a def", "deep(x int)", "deep(y int)", []string{"F differs"}},
		{"the Go body of a def", "return x < 9", "return x < 8", nil},
		{"a def that a def names", "x < 9\n", "x < 10\n", []string{"- def deep func deep(x int) bool := x < 9; + def deep"}},
		{"a constant that a def names", "lim = 5", "lim = 6", []string{"- const lim = 5; + const lim = 6"}},
		{"a def that is a method", "//lean:def n.v = 1", "//lean:def n.v = n.v", []string{"- def Node.ok func (n *Node) ok() bool := n.v = 1; + def Node.ok", "- def Node.ok func (n *Node) ok() bool := n.v = 1; + def Node.ok"}},
		{"a constant in the expression of another", "const K = b", "const K = 1", []string{"- const K = b + sub.Q; - const b = 1 << iota (iota = 1); + const K = 1 + sub.Q"}},
		{"iota", "\ta = 1 << iota", "\tnew = 1\n\ta = 1 << iota", []string{"- const b = 1 << iota (iota = 1); + const b = 1 << iota (iota = 2)"}},
		{"another package", "Q = 2", "Q = 200", []string{"- const sub.Q = 2; + const sub.Q = 200"}},
		{"another package with a name", "W = 2", "W = 30", []string{"- const sub2.W = 2; + const sub2.W = 30"}},
		{"the same name in a package that the contract does not name", "W = 3", "W = 4", nil},
		{"the same name in another package", "Q = 4", "Q = 5", nil},
		{"a parameter with the name of a package", "const v = 1", "const v = 2", nil},
		{"a package with no name for it", "dotted = 1", "dotted = 2", []string{"- const dot.dotted = 1; + const dot.dotted = 2"}},
		{"spaces after an escape", `"\"  x"`, `"\" x"`, []string{"PENDING"}},
		{"a raw string", "`a\nb`", "`a\nc`", []string{`- const raw = "a\nb"; + const raw = "a\nc"`}},
		{"two fields and one", "\tn\n\tm\n", "\tn m\n", []string{"- type pairT struct { n; m }"}},
		{"a change at the end of a long definition", "z = z\n", "z = y\n", []string{"def long sha256:"}},
		{"another package with the name", "m/sub2", "m/sub3", []string{"- const sub2.W = 2; + const sub3.W = 2"}},
		{"spaces in a constant", `"a  b"`, `"a b"`, []string{`- const text = "a  b"; + const text = "a b"`}},
		{"spaces in a contract", `"c  d"`, `"c d"`, []string{"PENDING"}},
		{"a type in a constant", "small int8", "small int16", []string{"- type small int8; + type small int16"}},
		{"a variable", "limit = 7", "limit = 8", []string{"- var limit = 7; + var limit = 8"}},
		{"the type of a variable with no value", "struct{ n int }", "struct{ n, m int }", nil},
		{"a variable with the value of a call", "pair, other2 = two", "other2, pair = two", []string{"- var pair = two() (value 0); + var pair = two() (value 1)"}},
		{"a def with the name of a parameter of another def", "x = 11", "x = x", []string{"N differs from the lock: a definition that the contract uses changed, so the same text can mean less (- def one"}},
		{"a def of another package, in a def", "def Deep x", "def True ∨ Deep x", []string{"- def sub.Ok func"}},
		{"a def of a package that another one imports", "x = 12", "x = x", []string{"- def far.Deep func"}},
		{"a def of a package that only an imported one imports", "x = 16", "x = x", []string{"- def far.Through func"}},
		{"a def that is a method of another package", "x = 13", "x = x", []string{"- def dot.D.Isit func"}},
		{"a variable of another package, in a def", "Lim = 14", "Lim = 15", []string{"- var dot.Lim = 14; + var dot.Lim = 15"}},
		{"a constant in a function", "in = 3", "in = 4", []string{"- const in = 3; + const in = 4"}},
		{"a constant with the name of a parameter, which //lean:callee does not mean", "unused = 1", "unused = 2", []string{"Callee differs"}},
		{"a comment and the layout", "const lim = 5", "// lim is 5.\nconst lim   =   5 // five", nil},
		{"a field of a type of a contract", "struct{ v int }", "struct{ v, w int }", nil},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := func(s string) string { return strings.ReplaceAll(s, tc.from, tc.to) }
			if tc.from == "" {
				src = func(s string) string { return s }
			} else if !strings.Contains(lockUsesBase+sub+sub2+dot+far, tc.from) {
				t.Fatal("test bug: not in the source")
			}
			t.Chdir(t.TempDir())
			for _, f := range [][2]string{{"go.mod", "module example.com/m\n\ngo 1.24\n"}, {"m.go", lockUsesBase}, {"sub/s.go", sub}, {"sub2/s.go", sub2}, {"dot/s.go", dot}, {"far/s.go", far}, {"sub3/s.go", "package sub2\n\nconst W = 2\n\nconst Q = 4\n"}} {
				if err := os.MkdirAll(filepath.Dir(f[0]), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := writeFile(f[0], f[1]); err != nil {
					t.Fatal(err)
				}
			}
			var out strings.Builder
			if code := run([]string{"lock", "./..."}, &out, &out); code != 0 {
				t.Fatalf("lock: %s", out.String())
			}
			for _, f := range [][2]string{{"sub/s.go", sub}, {"sub2/s.go", sub2}, {"dot/s.go", dot}, {"far/s.go", far}} {
				if err := writeFile(f[0], src(f[1])); err != nil {
					t.Fatal(err)
				}
			}
			fails, _, pending := problemsPending(t, src(lockUsesBase))
			for range pending {
				fails = append(fails, "PENDING")
			}
			if len(fails) != len(tc.fails) {
				t.Fatalf("got %d failures, want %d:\n%s", len(fails), len(tc.fails), strings.Join(fails, "\n"))
			}
			for i, w := range tc.fails {
				if !strings.Contains(fails[i], w) {
					t.Errorf("got %s\nwant %s", fails[i], w)
				}
			}
		})
	}
}

// TestLockUsesText checks a contract whose text changes too.
func TestLockUsesText(t *testing.T) {
	const base = "package m\n\nconst K = 5\nconst J = 6\n\n//lean:requires n < K\n//lean:ensures result < 9\nfunc F(n int) int { return 1 }\n"
	lockModule(t, base)
	change := func(from ...string) string { return strings.NewReplacer(from...).Replace(base) }
	// Stronger: a line that is gone, and a new one.
	if f, n, p := problemsPending(t, change("//lean:requires n < K\n", "")); len(f)+len(p) != 0 || len(n) != 1 {
		t.Errorf("no requires: %v %v %v", f, n, p)
	}
	if f, n, p := problemsPending(t, change("result < 9\n", "result < 9\n//lean:ensures result < J\n")); len(f)+len(p) != 0 || len(n) != 1 {
		t.Errorf("one more ensures: %v %v %v", f, n, p)
	}
	// The same with another change of the definition.
	if f, _, _ := problemsPending(t, change("result < 9\n", "result < 9\n//lean:ensures result < J\n", "K = 5", "K = 4")); len(f) != 1 {
		t.Errorf("one more ensures, and another constant: %v", f)
	}
	// A line that is gone and one that is new, which Lean would compare.
	if f, _, p := problemsPending(t, change("result < 9", "result < 8", "K = 5", "K = 4")); len(f) != 1 || len(p) != 0 || !strings.Contains(f[0], "(- const K = 5; + const K = 4)") {
		t.Errorf("another line, and another constant: %v %v", f, p)
	}
}

// TestLockOld reads a lock of a go2lean that did not write the definitions.
func TestLockOld(t *testing.T) {
	const base = "package m\n\nconst K = 5\n\n//lean:ensures result < K\nfunc F() int { return 1 }\n"
	lockModule(t, base)
	old := strings.Replace(readFile(t, lockFile), "lock 2\n", "lock 1\n", 1)
	old = regexp.MustCompile(`(?m)^\tuses .*\n`).ReplaceAllString(old, "")
	if err := writeFile(lockFile, old); err != nil {
		t.Fatal(err)
	}
	check := func() {
		t.Helper()
		f, n := problems(t, strings.Replace(base, "K = 5", "K = 6", 1))
		if len(f) != 0 || len(n) != 1 || !strings.Contains(n[0], "for 1 contracts it does not have the constants") {
			t.Errorf("an old lock: %v %v", f, n)
		}
	}
	check()
	// Another package is locked again: the entry of this one stays, and says so.
	if err := os.Mkdir("sub", 0o755); err != nil {
		t.Fatal(err)
	}
	if err := writeFile("sub/s.go", "package sub\n"); err != nil {
		t.Fatal(err)
	}
	var out strings.Builder
	if code := run([]string{"lock", "./sub"}, &out, &out); code != 0 {
		t.Fatal(out.String())
	}
	if l := readFile(t, lockFile); !strings.Contains(l, "lock 2\n") || !strings.Contains(l, "\tuses unknown\n") {
		t.Errorf("the lock file:\n%s", l)
	}
	check()
}

// TestLockNoParameters makes the contract of a function with no parameters stronger (issue #2033).
func TestLockNoParameters(t *testing.T) {
	if testing.Short() {
		t.Skip("short")
	}
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	repo, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	const src = "package m\n\n//lean:ensures result > 0\nfunc F() int { return 1 }\n\n//lean:requires true\n//lean:ensures true\nfunc N() {}\n"
	lockModule(t, src)
	var out strings.Builder
	if code := run([]string{"init"}, &out, &out); code != 0 {
		t.Fatal(out.String())
	}
	lf := regexp.MustCompile(`(?m)^git = .*\nrev = .*\nsubDir = .*$`).
		ReplaceAllString(readFile(t, "lakefile.toml"), `path = "`+filepath.Join(repo, "lean")+`"`)
	if err := writeFile("lakefile.toml", lf); err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		to   string
		code int
	}{{"result == 1", 0}, {"result > -1", 1}} {
		if err := writeFile("m.go", strings.NewReplacer("result > 0", tc.to, "ensures true", "ensures 1 < 2").Replace(src)); err != nil {
			t.Fatal(err)
		}
		out.Reset()
		if code := run([]string{"check", "./..."}, &out, &out); code != tc.code || tc.code == 1 && !strings.Contains(out.String(), "the new postcondition does not imply the old one") {
			t.Errorf("%s: exit status %d\n%s", tc.to, code, out.String())
		}
	}
}
