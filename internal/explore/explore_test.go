package explore

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

func lean(t *testing.T) string {
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	return filepath.Join("..", "..", "lean")
}

func TestRWMutex(t *testing.T) {
	res, err := Run(filepath.Join("testdata", "rwmutex"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]string{
		"OverlappingReaders":    "no deadlock, no panic and no data race",
		"PendingWriter":         "DEADLOCK",
		"WriteUnlockOfReadLock": "PANIC",
		"ReadUnlockOfWriteLock": "PANIC",
		"MissingReadLock":       "DATA RACE",
		"DeferredReceiver":      "no deadlock, no panic and no data race",
	}
	if len(res) != len(want) {
		t.Fatalf("%d systems, want %d", len(res), len(want))
	}
	for _, r := range res {
		if expected := want[r.System]; expected == "" || !strings.Contains(r.Output, expected) {
			t.Errorf("%s: want %q:\n%s", r.System, expected, r.Output)
		}
	}
}

// TestFindsDeadlock is the first half of the exit test of issue #7: the
// bounded check finds the seeded deadlock, with the Go positions.
func TestFindsDeadlock(t *testing.T) {
	res, err := Run(filepath.Join("..", "..", "examples", "pooldeadlock"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 1 || res[0].OK || !strings.Contains(res[0].Output, "DEADLOCK") {
		t.Fatalf("no deadlock found: %+v", res)
	}
	// The blocked goroutines are at wg.Wait and at the send of a result.
	for _, want := range []string{"pooldeadlock.go:32", "pooldeadlock.go:41"} {
		if !strings.Contains(res[0].Output, want) {
			t.Errorf("the trace has no %s:\n%s", want, res[0].Output)
		}
	}
	t.Log(res[0].Output)
}

// A send on a nil channel waits forever. The model took the nil channel for
// the first channel of the program, and found no deadlock (issue #185).
func TestNilChannel(t *testing.T) {
	res, err := Run(filepath.Join("testdata", "nilchan"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 1 || res[0].OK || !strings.Contains(res[0].Output, "DEADLOCK") ||
		!strings.Contains(res[0].Output, "nilchan.go:11") {
		t.Fatalf("no deadlock at the send on the nil channel: %+v", res)
	}
}

// TestInvariants is the exit test of step 1 of docs/design/tla.md: the
// //lean:always conditions of examples/pipeline hold in each state
// (examples.pipeline.Run.always_1 and always_2 prove it), and the search
// finds the state where the condition of pipelinebad is false.
func TestInvariants(t *testing.T) {
	res, err := Run(filepath.Join("..", "..", "examples", "pipeline"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 1 || !res[0].OK || !strings.Contains(res[0].Output, "each invariant holds") {
		t.Fatalf("pipeline: %+v", res)
	}
	res, err = Run(filepath.Join("testdata", "pipelinebad"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 1 || res[0].OK {
		t.Fatalf("pipelinebad: the false condition was not found: %+v", res)
	}
	// The condition is false after the third send, and the trace has the
	// positions of the goroutines there.
	for _, want := range []string{"INVARIANT len(in) + len(out) <= 2 is false", "after 6 steps", "pipelinebad.go:16", "pipelinebad.go:22"} {
		if !strings.Contains(res[0].Output, want) {
			t.Errorf("the output has no %q:\n%s", want, res[0].Output)
		}
	}
}

// A panic call is an assertion: the search finds the schedule where it runs.
func TestPanicCall(t *testing.T) {
	res, err := Run(filepath.Join("testdata", "unordered"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 1 || res[0].OK || !strings.Contains(res[0].Output, "PANIC") ||
		!strings.Contains(res[0].Output, "unordered.go:15") {
		t.Fatalf("the panic was not found: %+v", res)
	}
}

// TestSelectAndCalls is the exit test of step 2 of docs/design/tla.md: the
// worker pool of examples/cancel has no deadlock and no lost job for each
// point where the environment stops it (examples.cancel.Run.safe proves
// it), and the search finds the job that the worker of cancelbad drops.
func TestSelectAndCalls(t *testing.T) {
	res, err := Run(filepath.Join("..", "..", "examples", "cancel"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 1 || !res[0].OK {
		t.Fatalf("cancel: %+v", res)
	}
	res, err = Run(filepath.Join("testdata", "cancelbad"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	// The trace goes through the function that Run calls, and ends at the
	// panic of the check.
	if len(res) != 1 || res[0].OK || !strings.Contains(res[0].Output, "PANIC") ||
		!strings.Contains(res[0].Output, "goroutine 0 (submit)") || !strings.Contains(res[0].Output, "cancelbad.go:41") {
		t.Fatalf("cancelbad: the lost job was not found: %+v", res)
	}
}

// TestSelectRules checks the rules of select in the model against what Go
// does: each system of testdata/selects says what it must give.
func TestSelectRules(t *testing.T) {
	res, err := Run(filepath.Join("testdata", "selects"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]string{
		"Ready":              "no deadlock, no panic and no data race",
		"DefaultWithPartner": "PANIC",
		"CaseWithPartner":    "PANIC",
		"Both":               "PANIC",
		"Blocked":            "DEADLOCK",
		"SendClosed":         "PANIC",
		"Loop":               "no deadlock, no panic and no data race",
		"Forever":            "DEADLOCK",
	}
	if len(res) != len(want) {
		t.Fatalf("%d systems, want %d", len(res), len(want))
	}
	for _, r := range res {
		if !strings.Contains(r.Output, want[r.System]) {
			t.Errorf("%s: want %s:\n%s", r.System, want[r.System], r.Output)
		}
	}
}

// Calls of functions give the results that Go gives: testdata/calls panics
// if one does not. A //lean:always condition reads the variables of the
// //lean:system function while it is in a call.
func TestCalls(t *testing.T) {
	res, err := Run(filepath.Join("testdata", "calls"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 1 || !res[0].OK || !strings.Contains(res[0].Output, "each invariant holds") {
		t.Fatalf("calls: %+v", res)
	}
}

// The corrected pool has no deadlock; examples.pool.Pool.safe proves it.
func TestCorrectPool(t *testing.T) {
	res, err := Run(filepath.Join("..", "..", "examples", "pool"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 1 || !res[0].OK {
		t.Fatalf("pool: %+v", res)
	}
}

// An assignment of two variables computes the two values first. The model
// assigned them one after the other, and found a panic that Go does not
// have (issue #259).
func TestParallelAssign(t *testing.T) {
	res, err := Run(filepath.Join("testdata", "swap"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 1 || !res[0].OK {
		t.Fatalf("swap: %+v", res)
	}
}

// Go computes the argument of a deferred call at the defer statement. The
// model computed it at the return, and found a panic that Go does not have
// (issue #261).
func TestDeferArgument(t *testing.T) {
	res, err := Run(filepath.Join("testdata", "deferarg"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 1 || !res[0].OK {
		t.Fatalf("deferarg: %+v", res)
	}
}

// TestSharedMemory is the exit test of step 3 of docs/design/tla.md. The
// counter with a lock (examples/shared) has no data race, and its
// //lean:always condition holds. The same counter with no lock gives a
// trace to the data race, with the two goroutines and their Go positions.
// Two-phase commit with shared state (examples/twophase) is consistent,
// and the search finds the state where its version with a defect is not.
func TestSharedMemory(t *testing.T) {
	for _, dir := range []string{"shared", "twophase"} {
		res, err := Run(filepath.Join("..", "..", "examples", dir), lean(t))
		if err != nil {
			t.Fatal(err)
		}
		if len(res) != 1 || !res[0].OK || !strings.Contains(res[0].Output, "no data race, and each invariant holds") {
			t.Fatalf("%s: %+v", dir, res)
		}
	}
	res, err := Run(filepath.Join("testdata", "counterbad"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 1 || res[0].OK {
		t.Fatalf("counterbad: the data race was not found: %+v", res)
	}
	for _, want := range []string{"DATA RACE", "goroutine 1 (inc) at counterbad.go:12 (a write)", "goroutine 2 (inc) at counterbad.go:12 (a read)"} {
		if !strings.Contains(res[0].Output, want) {
			t.Errorf("the output has no %q:\n%s", want, res[0].Output)
		}
	}
	res, err = Run(filepath.Join("testdata", "twophasebad"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 1 || res[0].OK || !strings.Contains(res[0].Output, "INVARIANT !(s.a == committed && s.b == aborted)") {
		t.Fatalf("twophasebad: the state that is not consistent was not found: %+v", res)
	}
}

// TestSharedForms checks each form of shared memory: the name of each
// program of testdata/sharedmem says what the search must find. Go's race
// detector reports a race in the programs with Race in the name, and in no
// other one.
func TestSharedForms(t *testing.T) {
	res, err := Run(filepath.Join("testdata", "sharedmem"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 16 {
		t.Fatalf("%d programs, want 16", len(res))
	}
	for _, r := range res {
		var want string
		switch {
		case strings.HasSuffix(r.System, "OK"):
			want = "no deadlock, no panic and no data race"
		case strings.HasSuffix(r.System, "Race"):
			want = "DATA RACE"
		case strings.HasSuffix(r.System, "Panic"):
			want = "PANIC"
		}
		if want == "" || !strings.Contains(r.Output, want) || r.OK != strings.HasSuffix(r.System, "OK") {
			t.Errorf("%s: want %q:\n%s", r.System, want, r.Output)
		}
	}
}

// TestValues checks each form of value (strings, structs, arrays, slices
// and maps): the end of the name of each program of testdata/values says
// what the search must find. Each program checks its own results, and
// panics on a wrong one. In Go, the programs with Panic in the name panic,
// the race detector reports the ones with Race in the name, and each other
// one runs to its end.
func TestValues(t *testing.T) {
	res, err := Run(filepath.Join("testdata", "values"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 21 {
		t.Fatalf("%d programs, want 21", len(res))
	}
	for _, r := range res {
		var want string
		switch {
		case strings.HasSuffix(r.System, "Panic"):
			want = "PANIC"
		case strings.HasSuffix(r.System, "Race"):
			want = "DATA RACE"
		case strings.HasSuffix(r.System, "Invariant"):
			want = "INVARIANT forall i < len(votes) :: votes[i] <= 1 is false"
		default:
			want = "no deadlock, no panic and no data race"
		}
		if !strings.Contains(r.Output, want) || r.OK != strings.HasSuffix(r.System, "OK") {
			t.Errorf("%s: want %q, got:\n%s", r.System, want, r.Output)
		}
	}
}

// safeAgrees computes Conc.check, the check that S.safe is a proof of, for
// each program of the package in dir: it must be true for a program with OK at
// the end of its name, and false for each other one. The search of explore
// does not use it.
func safeAgrees(t *testing.T, dir string) {
	t.Helper()
	res, err := translate.Dir(dir, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	src := res.Gen
	for _, sys := range res.Systems {
		src += fmt.Sprintf("\n#guard Go2Lean.Conc.check %s.%s.system 1000 == %t\n", res.Namespace, sys, strings.HasSuffix(sys, "OK"))
		// The check of the certificate, which the proofs use, gives the same.
		src += fmt.Sprintf("\n#guard (Go2Lean.Conc.certificate %[1]s 1000).map (Go2Lean.Conc.checkCert %[1]s · false) == some %[2]t\n"+
			"\n#guard (Go2Lean.Conc.certificate %[1]s 1000).map (Go2Lean.Conc.checkCert %[1]s · true) == some (%[2]t && Go2Lean.Conc.checkTerm %[1]s 1000)\n",
			res.Namespace+"."+sys+".system", strings.HasSuffix(sys, "OK"))
	}
	file := filepath.Join(t.TempDir(), "Safe.lean")
	if err := os.WriteFile(file, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("lake", "env", "lean", file)
	cmd.Dir = lean(t)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Errorf("%s: Conc.check does not agree: %v\n%s", dir, err, out)
	}
}

// TestCertificateLimit checks that conc_cert%, which computes the states for a
// proof, gives an error for a program with no end of them, also if the states
// get larger and larger. Its layers must come to an end for each graph. The
// programs are not directly in testdata: TestSystems of internal/diff runs each
// one that is, and these do not end.
func TestCertificateLimit(t *testing.T) {
	res, err := translate.Dir(filepath.Join("testdata", "limit", "endless"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	src := res.Gen + "\nopen Go2Lean.Conc in\n#guard layersOf #[[1, 1], [0, 0, 2], [3, 3], []] == #[0, 2, 1, 0]\n"
	for _, sys := range res.Systems {
		src += fmt.Sprintf("\nexample : Go2Lean.Conc.Safe %[1]s :=\n  Go2Lean.Conc.cert_safe _ (conc_cert%% %[1]s) false (by decide +kernel)\n",
			res.Namespace+"."+sys+".system")
	}
	file := filepath.Join(t.TempDir(), "Endless.lean")
	if err := os.WriteFile(file, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("lake", "env", "lean", file)
	cmd.Dir = lean(t)
	out, _ := cmd.CombinedOutput()
	limit := strings.Count(string(out), "error: the program has more than 100000 reachable states")
	if limit != 2 || strings.Count(string(out), "error") != limit {
		t.Errorf("want the error of the limit for each of the 2 programs, and no other error:\n%.3000s", out)
	}
}

// TestSyncRules checks the rules of sync.WaitGroup (issues #933 and #952), of the
// deferred calls, of the end of main, and of assignments and arithmetic (issues
// #949 to #951 and #990 to #993), of named results (issue #1128), of
// context.WithCancel (issue #358), of switch and of a range over a map: the end of the name of each program
// says what the search must find, and it is what Go does (see the comments of
// the packages).
func TestSyncRules(t *testing.T) {
	for dir, c := range map[string]struct {
		n    int
		race string
	}{"waitgroup": {21, "WAITGROUP RACE"}, "defers": {4, ""}, "mainend": {5, "DATA RACE"}, "assigns": {31, "DATA RACE"},
		"context": {31, "DATA RACE"}, "results": {9, ""}, "switches": {17, "DATA RACE"}, "callexprs": {10, "DATA RACE"}, "texts": {13, "DATA RACE"}, "maprange": {14, ""}} {
		res, err := Run(filepath.Join("testdata", dir), lean(t))
		if err != nil {
			t.Fatal(err)
		}
		if len(res) != c.n {
			t.Errorf("%s: %d programs, want %d", dir, len(res), c.n)
		}
		safeAgrees(t, filepath.Join("testdata", dir))
		for _, r := range res {
			want := ""
			for suffix, w := range map[string]string{"OK": "no deadlock, no panic and no data race", "Race": c.race, "Panic": "PANIC", "Unknown": "PANIC", "Deadlock": "DEADLOCK"} {
				if strings.HasSuffix(r.System, suffix) {
					want = w
				}
			}
			if r.System == "Apart" || r.System == "Sibling" || r.System == "SecondFirst" {
				want = "PANIC" // Go does it in very few runs
			}
			if want == "" || !strings.HasPrefix(r.Output, want) || r.OK != strings.HasSuffix(r.System, "OK") {
				t.Errorf("%s.%s: want %q:\n%s", dir, r.System, want, r.Output)
			}
			if r.System == "AddInGoroutineRace" {
				// The trace names the Add and the Wait.
				for _, w := range []string{"(func) at waitgroup.go:38 (an Add)", "goroutine 0 (AddInGoroutineRace) at waitgroup.go:39 (a Wait)"} {
					if !strings.Contains(r.Output, w) {
						t.Errorf("the output has no %q:\n%s", w, r.Output)
					}
				}
			}
		}
	}
}

// TestHiddenRace checks the data races that only the default case of a select
// shows (issue #941): the end of the name of each program says what the search
// must find. NeverFull and LateDefault have no race in Go, and the check
// rejects them. LateReader has one that the race detector does not report.
func TestHiddenRace(t *testing.T) {
	dir := filepath.Join("testdata", "hiddenrace")
	res, err := Run(dir, lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 29 {
		t.Errorf("%d programs, want 29", len(res))
	}
	for _, r := range res {
		want := "DATA RACE\nthat the default case of a select hides"
		switch {
		case strings.HasSuffix(r.System, "Panic"):
			want = "PANIC"
		case r.System == "AddRace" || r.System == "BothRace":
			want = "WAITGROUP RACE\nthat the default case of a select hides"
		case strings.HasSuffix(r.System, "OK"):
			want = "no deadlock, no panic and no data race"
		}
		if !strings.HasPrefix(r.Output, want) || r.OK != strings.HasSuffix(r.System, "OK") {
			t.Errorf("%s: want %q:\n%s", r.System, want, r.Output)
		}
	}
	// The checks that S.safe is a proof of.
	safeAgrees(t, dir)
}

// TestReplicatedLog checks the replicated log (examples/replog), whose state
// has slices in an array and whose invariants have a forall. With the bug of
// testdata/replogbad, the leader counts a late ack, and commits an entry
// that no follower has.
func TestReplicatedLog(t *testing.T) {
	res, err := Run(filepath.Join("..", "..", "examples", "replog"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 1 || !res[0].OK || !strings.Contains(res[0].Output, "no data race, and each invariant holds") {
		t.Fatalf("replog: %+v", res)
	}
	res, err = Run(filepath.Join("testdata", "replogbad"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	want := "INVARIANT forall k < c.commit[0] :: len(c.logs[1]) > k || len(c.logs[2]) > k is false"
	if len(res) != 1 || res[0].OK || !strings.Contains(res[0].Output, want) {
		t.Fatalf("replogbad: the commit with no majority was not found: %+v", res)
	}
}
