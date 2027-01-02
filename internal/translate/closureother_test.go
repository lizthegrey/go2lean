package translate

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A literal as an argument of a function of another file (issue #1750): the copy
// of the function has the lines of that file, and an error in the copy belongs to
// the function that has the call.
func TestLiteralOfOtherFile(t *testing.T) {
	t.Parallel()
	const list = `package p

import "math/bits"

type List struct{ xs []int }

// Each calls f for each element.
func (l *List) Each(f func(x int)) {
	//lean:invariant true
	for _, x := range l.xs {
		f(x)
	}
}

func Lens(n int, f func(x int)) {
	//lean:invariant 0 <= i
	//lean:decreases n - i
	for i := 0; i < n; i++ {
		f(bits.Len8(uint8(i)))
	}
}

func Bad(f func(x int)) {
	c := make(chan int, 1)
	c <- 1
	f(cap(c))
}
`
	const use = `package p

//lean:requires l != nil
//lean:ensures 0 <= result
func Count(l *List) int {
	n := 0
	//lean:callee requires l != nil && n == 0
	//lean:callee ensures 0 <= n
	//lean:callee invariant 0 <= n && n <= iterations()
	//lean:requires 0 <= n && n < 1<<62
	//lean:ensures n == old(n) + 1
	l.Each(func(x int) { n++ })
	return n
}

//lean:ensures true
func Bits(n int) int {
	s := 0
	Lens(n, func(x int) { s = max(s, x) })
	return s
}

func UseBad() int {
	n := 0
	Bad(func(x int) { n += x })
	return n
}
`
	// The offsets of UseBad in the new text are those of Pad in list.go.
	pad := "\nfunc Pad(n int) int {\n" + strings.Repeat("\tn = n ^ 1\n", 600) + "\treturn n\n}\n"
	res, err := Sources(map[string][]byte{"list.go": []byte(list + pad), "use.go": []byte(use)}, Options{})
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"def Pad (n",
		"def Count_EachWith (n : (Option Int64)) (l : (Option List))",
		"/-- `func Count_EachWith(n *int, l *List)` (list.go:8), a function literal in Count -/",
		"/-- `func Count_EachFunc(n *int, x int)` (use.go:12), a function literal in Count -/",
		"/-- `func Bits_LensWith(s *int, n int)` (list.go:15), a function literal in Bits -/",
		"⦃ ((l ≠ none) ∧ (((n.getD default).toInt) = 0)) ∧ (n ≠ none) ⦄ Count_EachWith n l",
	} {
		if !strings.Contains(res.Gen, want) {
			t.Errorf("no %s in\n%s", want, res.Gen)
		}
	}
	for _, not := range []string{"def UseBad ", "def UseBad_BadWith", "sorry"} {
		if strings.Contains(res.Gen, not) {
			t.Errorf("%s in\n%s", not, res.Gen)
		}
	}
	// The errors of the copy of Bad are not those of Pad.
	dir := t.TempDir()
	for name, text := range map[string]string{"go.mod": "module p\n\ngo 1.24\n", "list.go": list + pad, "use.go": strings.Replace(use, "func UseBad", "//lean:ensures true\nfunc UseBad", 1)} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	needs, err := NeedsPackage(dir, Options{})
	if err != nil {
		t.Fatal(err)
	}
	blocked := map[string]bool{}
	for _, f := range needs.Funcs {
		for _, e := range f.Blockers {
			if e.Msg != noMeasure {
				blocked[f.Name] = true
			}
		}
	}
	if !blocked["UseBad_BadWith"] || blocked["Pad"] {
		t.Errorf("the functions with errors are %v", blocked)
	}
	// With a contract, the error is at the line of the other file.
	_, err = Sources(map[string][]byte{"list.go": []byte(list), "use.go": []byte(strings.Replace(use, "func UseBad", "//lean:ensures true\nfunc UseBad", 1))}, Options{})
	if err == nil || !strings.Contains(err.Error(), "list.go:24:") {
		t.Errorf("the error is %v, want one at list.go:24", err)
	}
}

// A comment of one file is not the contract of a loop of another one that has
// the next line number.
func TestLineOfOtherFile(t *testing.T) {
	t.Parallel()
	const list = `package p

func Each(xs []int, f func(x int)) {






	for _, x := range xs {
		f(x)
	}
}
`
	const use = `package p

//lean:ensures true
func Count(xs []int) int {
	n := 0
	m := 0

	// The line of this comment is the one before the loop of Each.
	//lean:invariant m == 0
	for range xs {
	}
	Each(xs, func(x int) { n++ })
	return n + m
}
`
	res, err := Sources(map[string][]byte{"list.go": []byte(list), "use.go": []byte(use)}, Options{})
	if err != nil {
		t.Fatal(err)
	}
	if n := strings.Count(res.Gen, "(m.toInt = 0)"); n != 1 {
		t.Errorf("the invariant is there %d times, want 1\n%s", n, res.Gen)
	}
}

// The comment of a function is not that of a loop on the line of the function.
func TestLoopsOnOneLine(t *testing.T) {
	t.Parallel()
	const src = `package p

import "slices"

//lean:ensures true
func F(s []int, b bool) (r int) { if b { for c := range slices.Chunk(s, 2) { r += len(c) } } else { for c := range slices.Chunk(s, 1) { r -= len(c) } }; return r }
`
	res, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
	if err != nil {
		t.Fatal(err)
	}
	if n := strings.Count(res.Gen, "slice3"); n != 2 {
		t.Errorf("%d chunks, want 2\n%s", n, res.Gen)
	}
}

// A file with another version of Go can mean another thing with the same text:
// before Go 1.22, a loop has one variable for all its rounds.
func TestOtherFileVersion(t *testing.T) {
	t.Parallel()
	const list = "package p\n\nfunc Each(xs []int, f func(x int)) {\n\tfor _, x := range xs {\n\t\tf(x)\n\t}\n}\n"
	const use = "package p\n\n//lean:ensures true\nfunc Count(xs []int) int {\n\tn := 0\n\tEach(xs, func(x int) { n++ })\n\treturn n\n}\n"
	for head, same := range map[string]bool{"": true, "//go:build go1.21\n\n": false} {
		_, err := Sources(map[string][]byte{"list.go": []byte(head + list), "use.go": []byte(use)}, Options{})
		if (err == nil) != same {
			t.Errorf("with %q: the error is %v", head, err)
		}
	}
}

// A //lean: line of the other file can name a package that the file of the call
// does not import, or that is another one there: the call stays.
func TestOtherFileContractImport(t *testing.T) {
	t.Parallel()
	const list = `package p

import "math"

//lean:requires n < math.MaxInt64
func Doc(n int, f func(x int)) { f(n + 1) }

func Loop(n int, f func(x int)) {
	//lean:invariant 0 <= i && i <= math.MaxInt64
	//lean:decreases n - i
	for i := 0; i < n; i++ {
		f(i)
	}
}

func Big() int { return math.MaxInt64 }
`
	const use = `package p
IMPORT
//lean:ensures true
func Count(n int) int {
	c := 0
	CALL(n, func(x int) { c = max(c, x) })
	return c
}

//lean:ensures true
func F(x float64) bool { return USE }
`
	for _, call := range []string{"Doc", "Loop"} {
		for _, test := range []struct {
			imp, use string
			lifts    bool
		}{
			{"", "x > 1", false},
			{"\nimport \"math\"\n", "math.IsNaN(x)", true},
			{"\nimport math \"math/bits\"\n", "math.Len(3) > 1", false},
		} {
			text := strings.NewReplacer("IMPORT", test.imp, "CALL", call, "USE", test.use).Replace(use)
			_, err := Sources(map[string][]byte{"list.go": []byte(list), "use.go": []byte(text)}, Options{})
			if (err == nil) != test.lifts || err != nil && !strings.Contains(err.Error(), "a function literal that changes the variable c") {
				t.Errorf("%s with %q: the error is %v", call, test.imp, err)
			}
		}
	}
}

// With import . the name of a function of another package can be that of another
// one in the file of the call, with the same type: the call stays.
func TestOtherFileDotImport(t *testing.T) {
	t.Parallel()
	const use = `package p

import . "unicode/utf8"

func F(c rune) int {
	n := 0
	pick(c, func(e int) { n = e })
	return n
}

func H(c rune) int { return RuneLen(c) }
`
	for path, lifts := range map[string]bool{"unicode/utf8": true, "unicode/utf16": false} {
		list := "package p\n\nimport . \"" + path + "\"\n\nfunc pick(c rune, f func(int)) { f(RuneLen(c)) }\n"
		out := liftSources(t, map[string][]byte{"list.go": []byte(list), "use.go": []byte(use)})
		if got := strings.Contains(string(out["use.go"]), "F_pickWith"); got != lifts {
			t.Errorf("with %s: the call is rewritten: %v, want %v", path, got, lifts)
		}
	}
}
