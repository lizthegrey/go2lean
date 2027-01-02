package diff

import (
	"fmt"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// The model of a recursive function does what Go does while its
// //lean:decreases measure gets smaller. For a call where it does not (Wrong,
// and Never below 0), the model says that it does not know, and never gives
// a value (issue #797).
func TestRecursion(t *testing.T) {
	t.Parallel()
	const cases = 40
	r, err := Run(filepath.Join("testdata", "recursion"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Mismatches) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	if r.Calls != 15*cases || !slices.Equal(r.Skipped, []string{"tally.add"}) {
		t.Errorf("%d calls, skipped %v", r.Calls, r.Skipped)
	}
	unknown := map[string]int{}
	for _, u := range r.Unknown {
		name, _, _ := strings.Cut(u.Call, "(")
		unknown[name]++
		if u.Lean != "panic" || !slices.Equal(u.Placeholders, []string{name + ".notDecreasing"}) {
			t.Errorf("unexpected unknown: %+v", u)
		}
		if name == "Never" && u.Go != "fatal" || name == "Wrong" && u.Go != "5" {
			t.Errorf("unexpected result of Go: %+v", u)
		}
	}
	if len(unknown) != 2 || unknown["Wrong"] == 0 || unknown["Never"] == 0 {
		t.Errorf("unknown calls %v, want only of Wrong and Never", unknown)
	}
}

// A call that reaches a recursive call whose measure does not get smaller is
// unknown, also through a function that only calls the recursive one: it is
// not a difference, and it does not count as an agreement.
func TestRecursionWrappers(t *testing.T) {
	t.Parallel()
	dir := filepath.Join("testdata", "recursionwrap")
	opts := Options{LeanDir: needLean(t), Cases: 40, Seed: 1}
	r, err := Run(dir, opts)
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Mismatches)+len(r.Skipped) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	got := map[string]int{}
	for _, u := range r.Unknown {
		got[u.Call]++
	}
	// The recursion stops for an argument below 5, and in each call of a
	// function whose name starts with Once.
	res, err := translate.Dir(dir, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	testPkgMu.Lock()
	calls, _, _ := makeCalls(res, opts, "")
	testPkgMu.Unlock()
	if len(calls) != r.Calls {
		t.Fatalf("%d calls, want %d", r.Calls, len(calls))
	}
	want := map[string]int{}
	for _, c := range calls {
		stops := strings.HasPrefix(c.fn.Name, "Once")
		if !stops {
			n, err := strconv.Atoi(strings.Trim(c.args[0].show, "{}"))
			if err != nil {
				t.Fatal(err)
			}
			stops = n < 5
		}
		if stops {
			want[callString(c.fn, c.args)]++
		}
	}
	for call := range maps.Keys(want) {
		if got[call] != want[call] {
			t.Errorf("%s: %d unknown calls, want %d", call, got[call], want[call])
		}
	}
	for call := range maps.Keys(got) {
		if want[call] == 0 {
			t.Errorf("%s is unknown, but its measure gets smaller", call)
		}
	}
}

// A function that can reach a recursion that stops, but does not in this
// call, keeps its differences and its agreements. A call that stops at a value
// that Lean computed before, here or in another package, is unknown.
func TestRecursionHidesNoDifference(t *testing.T) {
	t.Parallel()
	lib, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	toolchain, err := os.ReadFile(filepath.Join(filepath.Dir(lib), "lean-toolchain"))
	if err != nil {
		t.Fatal(err)
	}
	mod := t.TempDir()
	write := func(name, text string) {
		t.Helper()
		file := filepath.Join(mod, name)
		if err := os.MkdirAll(filepath.Dir(file), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(file, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", "module example.com/hid\n\ngo 1.24\n")
	write("lean-toolchain", string(toolchain))
	write("dlib/dlib.go", `package dlib

//lean:decreases n
func Bad(n int) int {
	if n >= 5 {
		return 1
	}
	return Bad(n + 1)
}

//lean:decreases n
func Good(n int) int {
	if n <= 0 {
		return 0
	}
	return Good(n - 1)
}
`)
	// With the defect lt-as-le, resl returns in Go and panics in the model: each
	// call of a function whose name starts with Diff differs.
	write("app/app.go", `package app

import "example.com/hid/dlib"

func resl() int {
	x := 4
	if x < 4 {
		panic("resl")
	}
	return x
}

func DiffBefore(n int) int { return resl() + dlib.Good(n) }

func Stop(n int) int { return dlib.Bad(n) }

func OnceStop() int { return dlib.Bad(2) }

func OnceStopTwin(n int) int { return OnceStop() + n }

//lean:decreases n
func At(n int) int {
	if n >= 5 {
		return 1
	}
	return At(n + 1)
}

func OnceAt() int { return At(2) }

func OnceAtTwin(n int) int { return OnceAt() + n }

// ZDiffBranch reaches OnceAt for one n that is not an input of the test.
func ZDiffBranch(n int) int {
	if n == 123456789 {
		return OnceAt()
	}
	return resl()
}

func ZDiffDep(n int) int { return resl() + dlib.Good(n) }

func ZSame(n int) int {
	if n == 123456789 {
		return OnceAt() + OnceStop()
	}
	return n
}
`)
	dep, err := translate.Dir(filepath.Join(mod, "dlib"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	write("dlib/dlib_gen.lean", dep.Gen)
	write("lakefile.toml", fmt.Sprintf("name = \"hid\"\n\n[[require]]\nname = \"go2lean\"\npath = %q\n\n[[lean_lib]]\nname = \"Verify\"\nsrcDir = \".\"\nroots = [%q]\n", filepath.ToSlash(lib), dep.GenModule))
	build := exec.Command("lake", "build", dep.GenModule)
	build.Dir = mod
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("lake build: %v\n%s", err, out)
	}
	r, err := Run(filepath.Join(mod, "app"), Options{LeanDir: mod, Cases: 20, Seed: 1, Defect: "lt-as-le"})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Skipped) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	differ, unknown := map[string]int{}, map[string]int{}
	for _, m := range r.Mismatches {
		name, _, _ := strings.Cut(m.Call, "(")
		differ[name]++
	}
	for _, u := range r.Unknown {
		name, _, _ := strings.Cut(u.Call, "(")
		unknown[name]++
	}
	// resl is a function with no parameters: one call.
	if want := map[string]int{"resl": differ["resl"], "DiffBefore": 20, "ZDiffBranch": 20, "ZDiffDep": 20}; differ["resl"] == 0 || !maps.Equal(differ, want) {
		t.Errorf("differences %v, want %v", differ, want)
	}
	for _, name := range []string{"Stop", "OnceStop", "OnceStopTwin", "At", "OnceAt", "OnceAtTwin"} {
		if unknown[name] == 0 {
			t.Errorf("no unknown call of %s: %v", name, unknown)
		}
	}
	if unknown["OnceStopTwin"] != 20 || unknown["OnceAtTwin"] != 20 || len(unknown) != 6 {
		t.Errorf("unknown calls %v", unknown)
	}
}

// The name of the recursion is cut from the result, and from no other panic.
func TestCutStop(t *testing.T) {
	for _, tc := range []struct{ in, out, name string }{
		{"panic " + translate.StopPrefix + "F.notDecreasing", "panic", "F.notDecreasing"},
		{"panic go2lean: F.notDecreasing", "panic go2lean: F.notDecreasing", ""},
		{"panic go2lean: bad input", "panic go2lean: bad input", ""},
		{"panic", "panic", ""},
		{"7", "7", ""},
	} {
		out, names := cutStop(tc.in)
		if out != tc.out || strings.Join(names, ",") != tc.name {
			t.Errorf("cutStop(%q) = %q, %v", tc.in, out, names)
		}
	}
}

// A panic or a string of the program that looks like the mark of a recursion
// is compared with Go, and the names of the harness are free for the program.
func TestRecursionMark(t *testing.T) {
	t.Parallel()
	const cases = 5
	// With the defect, Differs panics in the model and returns in Go.
	r, err := Run(filepath.Join("testdata", "recursionmark"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1, Defect: "lt-as-le"})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Skipped)+len(r.Unknown) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	for _, m := range r.Mismatches {
		if !strings.HasPrefix(m.Call, "Differs(") || m.Lean != "panic" {
			t.Errorf("unexpected difference: %+v", m)
		}
	}
	if len(r.Mismatches) != cases {
		t.Errorf("%d differences, want %d", len(r.Mismatches), cases)
	}
}

// In a package with state too, a call that stops at a value that Lean
// computed before is unknown.
func TestRecursionState(t *testing.T) {
	t.Parallel()
	const cases = 10
	r, err := Run(filepath.Join("testdata", "recursionstate"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Skipped)+len(r.Mismatches) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	unknown := map[string]int{}
	for _, u := range r.Unknown {
		name, _, _ := strings.Cut(u.Call, "(")
		unknown[name]++
	}
	if unknown["Plain"] != cases || unknown["Adds"] != cases {
		t.Errorf("unknown calls %v, want each call of Plain and Adds", unknown)
	}
}

// Recursive functions on //lean:heap nodes and on package variables that change (#1566). A
// call is unknown only where the measure does not get smaller.
func TestRecursionHeap(t *testing.T) {
	t.Parallel()
	const cases = 60
	r, err := Run(filepath.Join("testdata", "recursionheap"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Mismatches) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	if r.Calls != 12*cases || !slices.Equal(r.Skipped, []string{"sum"}) {
		t.Errorf("%d calls, skipped %v", r.Calls, r.Skipped)
	}
	unknown := map[string]int{}
	for _, u := range r.Unknown {
		name, _, _ := strings.Cut(u.Call, "(")
		unknown[name+" "+strings.Join(u.Placeholders, ",")]++
	}
	// In a random tree the heights are random, and round goes round a cycle.
	for _, name := range []string{"Cycle round.notDecreasing", "Node.find Node.find.notDecreasing", "walk walk.notDecreasing"} {
		if n := unknown[name]; n == 0 || n == cases {
			t.Errorf("%d unknown calls of %s, want some of %d", n, name, cases)
		}
		delete(unknown, name)
	}
	if len(unknown) != 0 {
		t.Errorf("unexpected unknown calls %v", unknown)
	}
}

// The default proof of a recursive function whose measure gets smaller
// builds, and that of one whose measure does not fails: the measure is an
// obligation of the proof (issue #797).
func TestRecursionProof(t *testing.T) {
	t.Parallel()
	for pkg, want := range map[string][]string{
		"recursionproof":     {"BadA", "BadBelow", "BadLiteral", "BadSame", "BadUp"},
		"recursionheapproof": {"BadCycle", "BadPost", "BadSame", "BadUp"}, // in HeapM (#1566)
	} {
		t.Run(pkg, func(t *testing.T) { recursionProof(t, pkg, want) })
	}
}

// A function of the heap calls a function value that go2lean does not see (#1566): the model
// runs it as Go does.
func TestUnseenResult(t *testing.T) {
	t.Parallel()
	const cases = 60
	r, err := Run(filepath.Join("testdata", "unseenresult"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 4*cases || len(r.Failed)+len(r.Mismatches)+len(r.Unknown) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
}

// For a proof, the result of the function value and the state after the call are unknown.
func TestUnseenResultProof(t *testing.T) {
	t.Parallel()
	recursionProof(t, "unseenresultproof", []string{"BadField", "BadGeneric", "BadGenericError", "BadGenericTwo", "BadPanic", "BadResult", "BadState", "BadTwice"})
}

// recursionProof checks that the default proofs of the functions want of the package fail, and
// that all the others build.
func recursionProof(t *testing.T, pkg string, want []string) {
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	res, err := translate.Dir(filepath.Join("testdata", pkg), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	proofs := translate.ProofFile(res, "")
	proofs = strings.Replace(proofs, "import "+res.GenModule+"\n", "", 1)
	src := res.Gen + "\nset_option experimental.vcgen true\n" + proofs
	out, err := runLeanFile(lean, src, false)
	if err == nil {
		t.Fatal("each proof builds")
	}
	// The theorem of each error.
	lines := strings.Split(src, "\n")
	failed := map[string]bool{}
	for _, m := range regexp.MustCompile(`(?m)^Refute\.lean:(\d+):\d+: error`).FindAllStringSubmatch(out, -1) {
		n, _ := strconv.Atoi(m[1])
		name := ""
		for _, l := range lines[:n] {
			if rest, ok := strings.CutPrefix(l, "theorem "); ok {
				name, _, _ = strings.Cut(rest, ".")
			}
		}
		failed[name] = true
	}
	got := slices.Sorted(maps.Keys(failed))
	if !slices.Equal(got, want) {
		t.Errorf("the proofs of %v fail, want %v\n%s", got, want, out)
	}
}

// The model has no capacity, so a call that slices past the length is unknown,
// if Go returns or panics.
func TestPastLength(t *testing.T) {
	t.Parallel()
	r, err := Run(filepath.Join("testdata", "pastlen"), Options{LeanDir: needLean(t), Cases: 20, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Mismatches)+len(r.Failed) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	returns := 0
	for _, u := range r.Unknown {
		if u.Lean != "panic" || !slices.Equal(u.Placeholders, []string{sliceCapacity}) {
			t.Errorf("unexpected unknown result: %+v", u)
		}
		if u.Go != "panic" {
			returns++
		}
	}
	if returns == 0 || returns == len(r.Unknown) {
		t.Errorf("Go returned in %d of %d unknown calls, want some of them", returns, len(r.Unknown))
	}
}
