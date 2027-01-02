package main

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const lockBase = `package m

// F is the contract.
//
//lean:requires n >= 0
//lean:ensures  result >= 0
func F(n int) int {
	//lean:invariant true
	for i := 0; i < n; i++ {
	}
	return n
}

// T is trusted.
//
//lean:trusted
//lean:ensures result >= 0
func T(n int) int { return n }

// G has no contract.
func G() {}
`

// lockModule makes a module in a directory, and locks it.
func lockModule(t *testing.T, src string) string {
	t.Helper()
	dir := t.TempDir()
	t.Chdir(dir)
	if err := writeFile("go.mod", "module example.com/m\n\ngo 1.24\n"); err != nil {
		t.Fatal(err)
	}
	if err := writeFile("m.go", src); err != nil {
		t.Fatal(err)
	}
	var out bytes.Buffer
	if code := run([]string{"lock", "./..."}, &out, &out); code != 0 {
		t.Fatalf("lock: %d\n%s", code, out.String())
	}
	return dir
}

// problems compares the code of src with the lock of the module.
func problems(t *testing.T, src string) (fails, notes []string) {
	t.Helper()
	fails, notes, _ = problemsPending(t, src)
	return fails, notes
}

// problemsPending is problems, and the changes that check leaves to Lean:
// the requires and ensures lines that are not the same, and not plainly
// stronger.
func problemsPending(t *testing.T, src string) (fails, notes []string, pending []*lockCmp) {
	t.Helper()
	if err := writeFile("m.go", src); err != nil {
		t.Fatal(err)
	}
	mods, err := scanModules([]string{"./..."})
	if err != nil {
		t.Fatal(err)
	}
	lock, err := readLock(filepath.Join(mods[0].root, lockFile))
	if err != nil {
		t.Fatal(err)
	}
	return lockProblems(lock, mods[0].entries, mods[0].scanned)
}

func TestLockFile(t *testing.T) {
	dir := lockModule(t, lockBase)
	b, err := os.ReadFile(filepath.Join(dir, lockFile))
	if err != nil {
		t.Fatal(err)
	}
	got := string(b)
	for _, want := range []string{
		"func . F\n\tsig func F(n int) int\n\trequires n >= 0\n\tensures result >= 0\n",
		"func . T\n\tsig func T(n int) int\n\ttrusted\n\tensures result >= 0\n\tbody sha256:",
	} {
		if !strings.Contains(got, want) {
			t.Errorf("lock file lacks %q:\n%s", want, got)
		}
	}
	if strings.Contains(got, "invariant") || strings.Contains(got, " G\n") {
		t.Errorf("lock file has an invariant or a function with no contract:\n%s", got)
	}
	if f, n := problems(t, lockBase); len(f)+len(n) != 0 {
		t.Errorf("unchanged code: %v %v", f, n)
	}
}

func TestLockChanges(t *testing.T) {
	for _, tc := range []struct {
		name     string
		from, to string
		fail     string // a part of the failure; "" if none
		note     string // a part of the note; "" if none
		pending  bool   // check leaves it to Lean (see lockcmp.go)
	}{
		{"changed", "//lean:ensures  result >= 0", "//lean:ensures  true", "", "", true},
		{"reworded spaces", "//lean:ensures  result >= 0", "//lean:ensures result  >=  0", "", "", false},
		{"removed requires", "//lean:requires n >= 0\n", "", "", "at least as strong", false},
		{"removed ensures", "//lean:ensures  result >= 0\n", "", "", "", true},
		{"added ensures", "//lean:ensures  result >= 0", "//lean:ensures  result >= 0\n//lean:ensures  result <= n", "", "at least as strong", false},
		{"added requires", "//lean:requires n >= 0", "//lean:requires n >= 0\n//lean:requires n < 100", "", "", true},
		{"always changed", "//lean:requires n >= 0", "//lean:always true\n//lean:requires n >= 0", "the line //lean:always true is new", "", false},
		{"removed function", "func F(n int) int {", "func F2(n int) int {", "the contract of F is removed", "F2 has a contract", false},
		{"removed contract", "//lean:requires n >= 0\n//lean:ensures  result >= 0\nfunc F", "func F", "the contract of F is removed", "", false},
		{"trusted", "//lean:ensures  result >= 0\nfunc F", "//lean:trusted\n//lean:ensures  result >= 0\nfunc F", "it is now //lean:trusted", "", false},
		{"may_panic", "//lean:ensures  result >= 0\nfunc F", "//lean:may_panic\n//lean:ensures  result >= 0\nfunc F", "it is now //lean:may_panic", "", false},
		{"on_panic", "//lean:ensures  result >= 0\nfunc F", "//lean:on_panic n > 9\n//lean:ensures  result >= 0\nfunc F", "the line //lean:on_panic n > 9 is new", "", false},
		{"may_block", "//lean:ensures  result >= 0\nfunc F", "//lean:may_block\n//lean:ensures  result >= 0\nfunc F", "it is now //lean:may_block", "", false},
		{"may_block with a reason", "//lean:ensures  result >= 0\nfunc F", "//lean:may_block it polls\n//lean:ensures  result >= 0\nfunc F", "it is now //lean:may_block", "", false},
		{"trusted body", "func T(n int) int { return n }", "func T(n int) int { return 0 }", "the body of a //lean:trusted function changed", "", false},
		{"trusted body formatting", "func T(n int) int { return n }", "func T(n int) int {\n\t// a comment\n\treturn n\n}", "", "", false},
		{"slice", "//lean:trusted\n", "//lean:trusted\n//lean:slice n\n", "the line //lean:slice n is new", "", false},
		{"reads", "//lean:trusted\n", "//lean:trusted\n//lean:reads n\n", "the line //lean:reads n is new", "", false},
		{"same_pointers", "//lean:trusted\n", "//lean:trusted\n//lean:same_pointers\n", "the line //lean:same_pointers is new", "", false},
		{"signature", "func F(n int) int {", "func F(n int64) int {", "the signature changed", "", false},
		{"new contract", "// G has no contract.\nfunc G() {}", "// G has one.\n//\n//lean:ensures true\nfunc G() {}", "", "G has a contract", false},
		{"new function", "func G() {}", "//lean:ensures true\nfunc H() {}", "", "H has a contract", false},
		{"invariant only", "//lean:invariant true", "//lean:invariant false\n\t//lean:decreases n", "", "", false},
		{"reordered", "//lean:requires n >= 0\n//lean:ensures  result >= 0", "//lean:ensures  result >= 0\n//lean:requires n >= 0", "", "", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			lockModule(t, lockBase)
			if !strings.Contains(lockBase, tc.from) {
				t.Fatalf("test bug: %q is not in the source", tc.from)
			}
			fails, notes, pend := problemsPending(t, strings.Replace(lockBase, tc.from, tc.to, 1))
			check := func(kind string, got []string, want string) {
				joined := strings.Join(got, "\n")
				if want == "" && len(got) > 0 || want != "" && !strings.Contains(joined, want) {
					t.Errorf("%s: got %q, want %q", kind, joined, want)
				}
			}
			check("failures", fails, tc.fail)
			check("notes", notes, tc.note)
			if (len(pend) > 0) != tc.pending {
				t.Errorf("pending: got %d, want pending %v", len(pend), tc.pending)
			}
		})
	}
}

func TestLockCheckFails(t *testing.T) {
	lockModule(t, lockBase)
	if err := writeFile("m.go", strings.Replace(lockBase, "//lean:ensures  result >= 0\nfunc F", "//lean:may_panic\n//lean:ensures  result >= 0\nfunc F", 1)); err != nil {
		t.Fatal(err)
	}
	var out, errOut bytes.Buffer
	if code := run([]string{"check", "./..."}, &out, &errOut); code != 1 {
		t.Fatalf("check: %d, want 1\n%s%s", code, out.String(), errOut.String())
	}
	if s := errOut.String(); !strings.Contains(s, "m.go:") || !strings.Contains(s, "differs from the lock") || !strings.Contains(s, "an agent must not") {
		t.Errorf("stderr: %s", s)
	}
	// Locking again accepts the change.
	if code := run([]string{"lock", "./..."}, &out, &errOut); code != 0 {
		t.Fatalf("lock: %d\n%s", code, errOut.String())
	}
	if f, _ := problems(t, strings.Replace(lockBase, "//lean:ensures  result >= 0\nfunc F", "//lean:may_panic\n//lean:ensures  result >= 0\nfunc F", 1)); len(f) != 0 {
		t.Errorf("after lock: %v", f)
	}
}

// A contract with no //lean:may_block, where the lock has it, is stronger, and
// the reason after it can change (issue #1140).
func TestLockMayBlockRemoved(t *testing.T) {
	const line = "//lean:ensures  result >= 0\nfunc F"
	with := strings.Replace(lockBase, line, "//lean:may_block it polls\n"+line, 1)
	dir := lockModule(t, with)
	if s := readFile(t, filepath.Join(dir, lockFile)); !strings.Contains(s, "\tmay_block it polls\n") {
		t.Errorf("the lock does not have the directive:\n%s", s)
	}
	for _, src := range []string{with, lockBase, strings.Replace(with, "it polls", "it waits", 1), strings.Replace(with, " it polls", "", 1)} {
		if f, _, pending := problemsPending(t, src); len(f)+len(pending) != 0 {
			t.Errorf("failures %v, pending %v for:\n%s", f, pending, src)
		}
	}
}

func TestLockMissingAndRemovedPackage(t *testing.T) {
	dir := lockModule(t, lockBase)
	if err := writeFile("sub/sub.go", "package sub\n\n//lean:ensures true\nfunc S() {}\n"); err != nil {
		t.Fatal(err)
	}
	var out bytes.Buffer
	if code := run([]string{"lock", "./..."}, &out, &out); code != 0 {
		t.Fatal(out.String())
	}
	// A lock of one package keeps the entries of the others.
	if code := run([]string{"lock", "./sub"}, &out, &out); code != 0 {
		t.Fatal(out.String())
	}
	b, _ := os.ReadFile(filepath.Join(dir, lockFile))
	if !strings.Contains(string(b), "func . F\n") || !strings.Contains(string(b), "func sub S\n") {
		t.Errorf("lock file:\n%s", b)
	}
	// A package that is gone fails, whichever packages check looks at.
	if err := os.RemoveAll("sub"); err != nil {
		t.Fatal(err)
	}
	mods, err := scanModules([]string{"."})
	if err != nil {
		t.Fatal(err)
	}
	lock, _ := readLock(filepath.Join(dir, lockFile))
	if fails, _, _ := lockProblems(lock, mods[0].entries, mods[0].scanned); len(fails) != 1 || !strings.Contains(fails[0], "sub.S is removed") {
		t.Errorf("failures: %v", fails)
	}
}

func TestReadLockErrors(t *testing.T) {
	dir := t.TempDir()
	for name, content := range map[string]string{
		"nover": "func . F\n\tsig func F()\n",
		"newer": "lock 3\n",
		"junk":  "lock 2\nhello\n",
	} {
		p := filepath.Join(dir, name)
		if err := os.WriteFile(p, []byte(content), 0o644); err != nil {
			t.Fatal(err)
		}
		if _, err := readLock(p); err == nil || name == "newer" && !strings.Contains(err.Error(), "a lock file of a newer go2lean") {
			t.Errorf("%s: %v", name, err)
		}
	}
}

const lockLits = `package m

func each(n int, f func(int)) {
	//lean:decreases n - i
	for i := 0; i < n; i++ {
		f(i)
	}
}

// F has no contract of its own, and its literals have.
func F(n int) int {
	total := 0
	//lean:requires x >= 0
	//lean:ensures total == old(total) + x
	add := func(x int) { total += x }
	var down func(int)
	//lean:requires k >= 0
	//lean:ensures true
	//lean:decreases k
	down = func(k int) {
		if k > 0 {
			down(k - 1)
		}
	}
	var (
		//lean:ensures result == n
		get = func() int { return n }
	)
	//lean:callee requires total >= 0
	//lean:callee ensures total >= 0
	//lean:callee invariant total >= 0
	//lean:ensures total == 1
	each(n, func(int) { total = 1 })
	//lean:ensures total == 2
	each(n, func(int) { total = 2 })
	//lean:invariant true
	//lean:decreases n - i
	for i := 0; i < n; i++ {
		add(i)
	}
	down(n)
	return get()
}
`

// TestLockNewLiteral has a lock with no literal of F, as one of an older go2lean: new ones are notes.
func TestLockNewLiteral(t *testing.T) {
	const from = "	//lean:invariant true\n	for i := 0; i < n; i++ {\n	}\n"
	if !strings.Contains(lockBase, from) {
		t.Fatal("test bug")
	}
	lockModule(t, lockBase)
	fails, notes := problems(t, strings.Replace(lockBase, from, "	//lean:ensures true\n	h := func() {}\n	h()\n", 1))
	if len(fails) != 0 || len(notes) != 1 || !strings.Contains(notes[0], "F.h has a contract") {
		t.Errorf("failures %q, notes %q", fails, notes)
	}
}

// TestLockLiterals locks the contracts of function literals (issue #956).
func TestLockLiterals(t *testing.T) {
	dir := lockModule(t, lockLits)
	b, err := os.ReadFile(filepath.Join(dir, lockFile))
	if err != nil {
		t.Fatal(err)
	}
	_, got, _ := strings.Cut(string(b), "lock 2\n")
	const want = `
func . F.add
	sig func(x int)
	requires x >= 0
	ensures total == old(total) + x

func . F.down
	sig func(k int)
	requires k >= 0
	ensures true

func . F.func
	sig func(int)
	callee requires total >= 0
	callee ensures total >= 0
	ensures total == 1

func . F.func#2
	sig func(int)
	ensures total == 2

func . F.get
	sig func() int
	ensures result == n
`
	if got != want {
		t.Errorf("lock file:\n%s\nwant:\n%s", got, want)
	}
	for _, tc := range []struct{ name, from, to, fail, note string }{
		{"unchanged", "x >= 0", "x >= 0", "", ""},
		{"spaces", "//lean:requires x >= 0", "//lean:requires  x  >= 0", "", ""},
		{"weaker ensures", "total == old(total) + x", "true", "F.add differs from the lock: the contract of a function literal changed", ""},
		{"removed ensures", "	//lean:ensures total == old(total) + x\n", "", "F.add differs from the lock: the contract of a function literal changed", ""},
		{"more requires", "//lean:requires k >= 0", "//lean:requires k >= 0\n	//lean:requires k < 5", "F.down differs", ""},
		{"may_panic", "//lean:requires k >= 0", "//lean:requires k >= 0\n	//lean:may_panic", "F.down differs from the lock: it is now //lean:may_panic", ""},
		{"removed contract", "		//lean:ensures result == n\n", "", "the contract of F.get is removed", ""},
		{"removed literal", "	//lean:ensures total == 2\n	each(n, func(int) { total = 2 })\n", "", "the contract of F.func#2 is removed", ""},
		{"parameter type", "add := func(x int) {", "add := func(x int64) {", "the signature changed", ""},
		{"callee ensures", "//lean:callee ensures total >= 0", "//lean:callee ensures true", "the line //lean:callee ensures total >= 0 is gone", ""},
		{"callee requires", "//lean:callee requires total >= 0", "//lean:callee requires total > 0", "the line //lean:callee requires total > 0 is new", ""},
		{"callee requires removed", "	//lean:callee requires total >= 0\n", "", "", ""},
		{"callee ensures added", "//lean:callee ensures total >= 0", "//lean:callee ensures total >= 0\n	//lean:callee ensures n == n", "", ""},
		{"callee invariant", "//lean:callee invariant total >= 0", "//lean:callee invariant true", "", ""},
		{"removed requires", "	//lean:requires x >= 0\n", "", "", "F.add differs from the lock, and is at least as strong"},
		{"more ensures", "//lean:ensures result == n", "//lean:ensures result == n\n		//lean:ensures true", "", "at least as strong"},
		{"new contract", "	down(n)\n", "	//lean:ensures true\n	h := func() {}\n	h()\n	down(n)\n", "F.h is a function literal with a contract that contracts.lock does not have", ""},
		{"a new literal with the old contract", "	//lean:requires x >= 0\n	//lean:ensures total == old(total) + x\n	add := ", "	{\n		total := 0\n		//lean:requires x >= 0\n		//lean:ensures total == old(total) + x\n		add := func(x int) { total += x }\n		add(1)\n	}\n	//lean:requires x >= 0\n	//lean:ensures true\n	add := ", "F.add#2 is a function literal with a contract", ""},
		{"a contract of a loop body", "	//lean:invariant true\n	//lean:decreases n - i\n	for", "	//lean:ensures true\n	for", "F.loop is a function literal with a contract", ""},
	} {
		if !strings.Contains(lockLits, tc.from) {
			t.Fatalf("%s: test bug: %q is not in the source", tc.name, tc.from)
		}
		fails, notes, pending := problemsPending(t, strings.Replace(lockLits, tc.from, tc.to, 1))
		for _, c := range []struct {
			kind, want string
			got        []string
		}{{"failures", tc.fail, fails}, {"notes", tc.note, notes}} {
			joined := strings.Join(c.got, "\n")
			if c.want == "" && joined != "" || !strings.Contains(joined, c.want) {
				t.Errorf("%s: %s: got %q, want %q", tc.name, c.kind, joined, c.want)
			}
		}
		if len(pending) != 0 {
			t.Errorf("%s: a function literal is left to Lean", tc.name)
		}
	}
}
