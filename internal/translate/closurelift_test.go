package translate

import (
	"fmt"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"
	"time"
)

// liftSources gives the texts of the files after liftLits, or nil if it lifts
// nothing. Each new text must type-check, and keep the meaning of its names.
func liftSources(t *testing.T, srcs map[string][]byte) map[string][]byte {
	t.Helper()
	fset := token.NewFileSet()
	var files []*ast.File
	for _, name := range slices.Sorted(maps.Keys(srcs)) {
		f, err := parser.ParseFile(fset, name, srcs[name], parser.ParseComments)
		if err != nil {
			t.Fatal(err)
		}
		files = append(files, f)
	}
	conf := types.Config{Importer: importer.ForCompiler(fset, "source", nil)}
	check := func(files []*ast.File) (*types.Package, *types.Info, error) {
		info := &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{},
			Scopes: map[ast.Node]*types.Scope{}, Selections: map[*ast.SelectorExpr]*types.Selection{}, Instances: map[*ast.Ident]types.Instance{}, Implicits: map[ast.Node]types.Object{}}
		pkg, err := conf.Check("p", fset, files, info)
		if err != nil {
			t.Errorf("a new file does not type-check: %v", err)
		}
		return pkg, info, err
	}
	pkg, info, err := check(files)
	if err != nil {
		t.FailNow()
	}
	_, _, _, out, _ := liftLits(fset, pkg, info, files, srcs, check)
	return out
}

// liftWith lifts the literals of a file, and tells if sameLifted accepts the
// new file. The new package also has the declarations in extra.
func liftWith(t *testing.T, name string, src []byte, extra string) (string, bool) {
	t.Helper()
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, name, src, parser.ParseComments)
	if err != nil {
		t.Fatal(err)
	}
	info := &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{},
		Scopes: map[ast.Node]*types.Scope{}, Selections: map[*ast.SelectorExpr]*types.Selection{}, Instances: map[*ast.Ident]types.Instance{}, Implicits: map[ast.Node]types.Object{}}
	conf := types.Config{Importer: importer.ForCompiler(fset, "source", nil)}
	pkg, err := conf.Check("p", fset, []*ast.File{f}, info)
	if err != nil {
		t.Fatal(err)
	}
	l := liftClosures(fset, pkg, info, []*ast.File{f}, map[string][]byte{name: src})
	if l == nil {
		return "", true
	}
	files := l.files
	if extra != "" {
		e, err := parser.ParseFile(fset, "extra.go", "package p\n"+extra, 0)
		if err != nil {
			t.Fatal(err)
		}
		files = append(files, e)
	}
	liftedInfo := &types.Info{Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{}}
	liftedPkg, err := conf.Check("p", fset, files, liftedInfo)
	if err != nil {
		t.Fatalf("the lifted file does not type-check: %v", err)
	}
	return string(l.srcs[name]), l.sameLifted(fset, liftedPkg, liftedInfo, pkg, info)
}

// sameLifted sees that a name in a body means another thing in the new
// package: here a declaration of the package hides one of Go.
func TestLiftedNames(t *testing.T) {
	t.Parallel()
	const src = `package p

import "strings"

type G[T any] struct{ v T }

func (g *G[T]) set(v T) { g.v = v }

type E struct {
	G[string]
	strings.Builder
	*H
}

type H struct{ next *E }

func use(e E) (s string) {
	e.set("a")
	switch x := any(e.v).(type) {
	case string:
		s = x
	}
	return G[string]{v: s}.v
}

func F(a int) string {
	n, s := 0, ""
	f := func(x int) {
		n = min(x, 3)
		var k uint8 = 200
		if s = "x"; true && k > 100 {
			n++
		}
	}
	f(a)
	return s
}
`
	for _, test := range []struct {
		extra string
		same  bool
	}{
		{"", true},
		{"type T int; func max(a int) int { return a }", true},
		{"func min(a, b int) int { return a }", false},
		{"const true = 1 > 2", false},
		{"type uint8 int", false},
	} {
		if text, same := liftWith(t, "f.go", []byte(src), test.extra); text == "" || same != test.same {
			t.Errorf("with %q in the package: same = %v, want %v\n%s", test.extra, same, test.same, text)
		}
	}
}

// The rewrite of liftClosures is in the trust base, so this test runs each
// program of testdata/liftrun/programs.go and its rewritten text in Go, on the same
// inputs: the results, the panics and the memory of the slice argument are the
// same.
func TestLiftedProgramsRun(t *testing.T) {
	t.Parallel()
	srcs := map[string][]byte{}
	for _, name := range []string{"others.go", "programs.go", "third.go"} {
		text, err := os.ReadFile(filepath.Join("testdata", "liftrun", name))
		if err != nil {
			t.Fatal(err)
		}
		srcs[name] = text
	}
	texts := liftSources(t, srcs)
	src := slices.Concat(srcs["programs.go"], srcs["others.go"])
	lifted := string(texts["programs.go"]) + string(texts["others.go"])
	fn := regexp.MustCompile(`(?m)^func (C\d+)\(`)
	made := regexp.MustCompile(`(?m)^func (?:\(.*\) )?(C\d+)_\w+[\[(]`)
	rewritten := map[string]bool{}
	for _, m := range made.FindAllStringSubmatch(lifted, -1) {
		rewritten[m[1]] = true
	}
	// A range over strings.Lines or slices.Chunk becomes a loop, with no new function.
	isStd := regexp.MustCompile(`range (strings\.Lines|slices\.Chunk)\b`)
	ranges := func(text string) map[string]int {
		n := map[string]int{}
		name := ""
		for _, line := range strings.Split(text, "\n") {
			if strings.HasPrefix(line, "func ") {
				name = ""
				if m := fn.FindStringSubmatch(line); m != nil {
					name = m[1]
				}
			}
			n[name] += len(isStd.FindAllString(line, -1))
		}
		return n
	}
	after := ranges(lifted)
	for name, n := range ranges(string(src)) {
		if n > 0 && after[name] == 0 {
			rewritten[name] = true
		}
	}
	var kept []string
	var tables strings.Builder
	for _, pkg := range []string{"p", "q"} {
		fmt.Fprintf(&tables, "var %sFuncs = map[string]fn{\n", pkg)
		for _, m := range fn.FindAllStringSubmatch(string(src), -1) {
			fmt.Fprintf(&tables, "\t%q: %s.%s,\n", m[1], pkg, m[1])
			if pkg == "p" && !rewritten[m[1]] {
				kept = append(kept, m[1])
			}
		}
		tables.WriteString("}\n")
	}
	// Those keep the literal: a hidden name, a literal that is stored, compared
	// or deferred, an argument of a function that does one of these, a range over
	// an iterator that go2lean does not rewrite, and so on.
	if want := "C03 C23 C44 C45 C47 C48 C51 C53 C54 C55 C56 C60 C62 C64 C68 C69 C72 C84 C85 C86 C87 C88 C89 C90 C91 C92 C93 C94 C95 C96 C97 C104 C108 C109 C110 C112 C113 C114 C115 C116 C117 C120 C126 C128 C129 C130"; strings.Join(kept, " ") != want {
		t.Errorf("the programs that keep all their literals: %s, want %s", strings.Join(kept, " "), want)
	}
	dir := t.TempDir()
	out := map[string]string{
		"go.mod":  "module lifted\n\ngo 1.24\n",
		"main.go": liftRunMain + tables.String(),
	}
	for name, text := range srcs {
		out["p/"+name] = string(text)
		out["q/"+name] = regexp.MustCompile(`(?m)^package p$`).ReplaceAllString(string(texts[name]), "package q")
	}
	for name, text := range out {
		if err := os.MkdirAll(filepath.Dir(filepath.Join(dir, name)), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	cmd := exec.Command("go", "run", ".")
	cmd.Dir = dir
	if out, err := cmd.CombinedOutput(); err != nil || string(out) != "" {
		t.Errorf("the programs differ: %v\n%s", err, out)
	}
}

// liftRunMain prints the calls where a function of p and of q differ.
const liftRunMain = `package main

import (
	"fmt"
	"lifted/p"
	"lifted/q"
)

type fn = func(int, int, []int) (int, []int)

func run(f fn, a, b int, s []int) (out string) {
	s = append(make([]int, 0, len(s)+3), s...)
	defer func() {
		if r := recover(); r != nil {
			out = fmt.Sprint("panic ", r)
		}
		out += fmt.Sprint(" s=", s, s[:cap(s)])
	}()
	x, y := f(a, b, s)
	return fmt.Sprint(x, y, y == nil)
}

func main() {
	for name, f := range pFuncs {
		for _, a := range []int{0, 1, -3, 4, 7, 19} {
			for _, b := range []int{0, 2, -1, 5} {
				for _, s := range [][]int{nil, {1}, {3, -2}, {5, 1, 4}, {2, 2, 7, -9, 1}} {
					if x, y := run(f, a, b, s), run(qFuncs[name], a, b, s); x != y {
						fmt.Println(name, a, b, s, "\n ", x, "\n ", y)
					}
				}
			}
		}
	}
}

`

// A literal that does not lift stays, and the others lift: the rewrite ends
// (issue #1818). The ones that stay are at the first level, in a literal, and
// in the same function as one that lifts.
func TestLiftEnds(t *testing.T) {
	t.Parallel()
	const src = `package p

type L struct{ xs []int }

func (l *L) Each(f func(x int)) {
	for _, x := range l.xs {
		f(x)
	}
}

func Stays(l *L) int {
	type K int
	var k K
	l.Each(func(x int) { k++ })
	n := 0
	l.Each(func(x int) { n += x })
	return int(k) + n
}

func Lifts(l *L) int {
	n := 0
	l.Each(func(x int) { n++ })
	return n
}

func Inner(l *L) int {
	n := 0
	l.Each(func(x int) {
		type K int
		var k K
		l.Each(func(y int) { k++ })
		l.Each(func(y int) { n += y })
		n += int(k)
	})
	return n
}
`
	done := make(chan string, 1)
	go func() { done <- string(liftSources(t, map[string][]byte{"f.go": []byte(src)})["f.go"]) }()
	select {
	case text := <-done:
		for _, want := range []string{"func Lifts_EachWith(", "func Stays_EachWith", "l.Each(func(x int) { k++ })"} {
			if !strings.Contains(text, want) {
				t.Errorf("no %s in\n%s", want, text)
			}
		}
	case <-time.After(20 * time.Second):
		t.Fatal("the rewrite does not end")
	}
}
