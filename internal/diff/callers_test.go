package diff

import (
	"fmt"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

// Supply only the prefix observed in Go as the opaque stack input. The
// model must reproduce the count and every word, including the old tail.
func TestRuntimeCallers(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString("import Go2Lean.Host\nopen Go2Lean\n")
	list := func(xs []uintptr) string { return strings.ReplaceAll(fmt.Sprint(xs), " ", ", ") }
	check := func(skip int, before, frames, after []uintptr, n int) {
		fmt.Fprintf(&src, `
example (h : callerPCs 7 (%d) = Slice.ofList %s) :
    (Std.runtimeCallers (%d) (Slice.ofList %s)).run { tick := 7 } =
      .ok (((%d : Int64), Slice.ofList %s), { tick := 8 }) := by
  rw [Std.runtimeCallers_run, h]
  rfl
`, skip, list(frames), skip, list(before), n, list(after))
	}
	for _, size := range []int{0, 1, 3, 16} {
		for _, skip := range []int{-1, 0, 2, 1000000} {
			pcs := make([]uintptr, size)
			for i := range pcs {
				pcs[i] = uintptr(100 + i)
			}
			before := append([]uintptr(nil), pcs...)
			n := runtime.Callers(skip, pcs)
			check(skip, before, pcs[:n], pcs, n)
		}
	}
	// More frames than fit. Go never exposes the rest to the caller.
	check(0, []uintptr{42}, []uintptr{5, 6}, []uintptr{5}, 1)
	// The second call uses the next tick and overwrites just one entry.
	src.WriteString(`
example (a : callerPCs 7 0 = Slice.ofList [7,8]) (b : callerPCs 8 0 = Slice.ofList [9]) :
    (do
      let (_, pc) ← Std.runtimeCallers 0 (Slice.ofList [1,2,3])
      Std.runtimeCallers 0 pc : GoIO (GoInt × Slice UInt64)).run {tick := 7} =
        .ok ((1, Slice.ofList [9,8,3]), {tick := 9}) := by
  simp only [StateT.run_bind, Std.runtimeCallers_run, a, b, Slice.copyInto, pure_bind, Nat.reduceAdd]
  rfl
`)
	if out, err := runLeanFile(lean, src.String(), false); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}

// TestRuntimeFuncForPC checks nil observations against Go and feeds one
// actual lookup to Lean. The mapping checks the supplied PC.
func TestRuntimeFuncForPC(t *testing.T) {
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var missing *runtime.Func
	if missing.Name() != "" {
		t.Fatal("nonempty nil name")
	}
	func() {
		defer func() {
			if recover() == nil {
				t.Fatal("FileLine on nil returned")
			}
		}()
		missing.FileLine(0)
	}()
	pc, _, _, ok := runtime.Caller(0)
	if !ok {
		t.Fatal("missing caller")
	}
	fn := runtime.FuncForPC(pc)
	file, line := fn.FileLine(pc)
	src := fmt.Sprintf(`import Go2Lean.Host
open Go2Lean

example : Std.runtimeFuncName none = .ok (.ofString "") := rfl
example : Std.runtimeFuncFileLine none 0 =
    .error (.panic "invalid memory address or nil pointer dereference") := rfl

def observed : RuntimeFunc := ⟨%s, fun p => if p = %d then (%s, %d) else (default, 0)⟩

example (h : funcAtPC 7 %d = some observed) :
    (Std.runtimeFuncForPC %d).run {tick := 7} = .ok (some observed, {tick := 8}) := by
  rw [Std.runtimeFuncForPC_run, h]
example : Std.runtimeFuncName (some observed) = .ok %s := rfl
example : Std.runtimeFuncFileLine (some observed) %d = .ok (%s, %d) := rfl
`, stringValue(fn.Name()).leanLit, pc, stringValue(file).leanLit, line, pc, pc, stringValue(fn.Name()).leanLit, pc, stringValue(file).leanLit, line)
	if out, err := runLeanFile(lean, src, false); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	rep, err := Run(filepath.Join("testdata", "runtimefunc"), Options{LeanDir: lean, Cases: 4, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	// An input stand-in is reported on the first read and on differences.
	// A random PC usually has no function, just like the stand-in.
	if rep.Calls != 8 || len(rep.Unknown) == 0 || len(rep.Mismatches) != 0 {
		t.Fatalf("%d calls, unknown %v, mismatches %v", rep.Calls, rep.Unknown, rep.Mismatches)
	}
}
