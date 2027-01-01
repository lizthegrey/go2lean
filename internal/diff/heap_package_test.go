package diff

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// TestHeapPackage is a handwritten caller of the generated stack package.
// Check references, unrelated stores, the world and panic propagation.
func TestHeapPackage(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	res, err := translate.Dir(filepath.Join("..", "..", "examples", "stack"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	src := res.Gen + fmt.Sprintf(`
set_option experimental.vcgen true
namespace %[1]s

-- One copy of each imported store. The caller has its own unrelated state.
structure Caller where
  world : World := {}
  nodes : Store Node := default
  stacks : Store Stack := default
  saved : Store Int64 := default

instance : HasWorld Caller := ⟨Caller.world, fun h w => { h with world := w }, fun _ _ => rfl⟩

def imported : Heap.Package Caller Mem where
  get h := { world := h.world, heapNode := h.nodes, heapStack := h.stacks }
  put h t := { h with world := t.world, nodes := t.heapNode, stacks := t.heapStack }
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl
  world_get _ := rfl

-- The caller retains the address from New and observes Push on the same stack.
def useStack (v : Int64) : HeapM Caller Int64 := do
  let s ← Heap.liftPackage imported New
  Heap.liftPackage imported (Stack.Push s v)
  Heap.liftPackage imported (Stack.Pop s)

example (v : Int64) : (useStack v).run' {} = .ok v := by rfl

example (x : HeapM Mem Unit) (h h' : Caller)
    (hr : (Heap.liftPackage imported x).run h = .ok ((), h')) :
    h'.saved = h.saved :=
  Heap.liftPackage_frame imported x Caller.saved (fun _ _ => rfl) hr

-- vcgen sees the call's frame, even though it allocates a Stack.
example (h0 : Caller) :
    ⦃ fun h => h = h0 ⦄ Heap.liftPackage imported New
    ⦃ fun s h => s ≠ none ∧ h.saved = h0.saved ⦄ := by
  vcgen [New]
  all_goals simp_all [imported]

-- Input ticks and error results cross package boundaries.
def ticks : HeapM Caller (Nat × Nat × Nat) := do
  let a ← World.fresh
  let b ← Heap.liftPackage imported (World.fresh : HeapM Mem Nat)
  let c ← World.fresh
  return (a, b, c)

example (h : Caller) :
    ticks.run h = .ok ((h.world.tick, h.world.tick + 1, h.world.tick + 2),
      { h with world := { tick := h.world.tick + 3 } }) := by rfl

example (h : Caller) :
    (Heap.liftPackage imported (Stack.Pop none)).run h =
      .error (.panic "invalid memory address or nil pointer dereference") := by rfl

end %[1]s
`, res.Namespace)
	if out, err := runLeanFile(lean, src, false); err != nil {
		t.Fatalf("calling stack through its package projection: %v\n%s", err, out)
	}
}

// TestGeneratedPackageHeap builds the generated modules without editing their
// imports. The examples exercise a diamond, a marked store and a shared world.
func TestGeneratedPackageHeap(t *testing.T) {
	leanDir := needLean(t)
	work := t.TempDir()
	fixture := filepath.Join("..", "translate", "testdata", "pkgstatedep")
	run := func(args ...string) {
		t.Helper()
		cmd := exec.Command("lake", append([]string{"env", "lean", "--root=" + work}, args...)...)
		cmd.Dir = leanDir
		cmd.Env = append(os.Environ(), "LEAN_PATH="+work)
		out, err := cmd.CombinedOutput()
		if err != nil || strings.Contains(string(out), "sorry") {
			t.Fatalf("Lean %v: %v\n%s", args, err, out)
		}
	}
	for _, pkg := range []string{"lib", "left", "right", "app"} {
		res, err := translate.Dir(filepath.Join(fixture, pkg), translate.Options{Imported: pkg != "app"})
		if err != nil {
			t.Fatal(err)
		}
		base := filepath.Join(work, filepath.FromSlash(strings.ReplaceAll(res.GenModule, ".", "/")))
		if err := os.MkdirAll(filepath.Dir(base), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(base+".lean", []byte(res.Gen), 0o644); err != nil {
			t.Fatal(err)
		}
		run("-o", base+".olean", base+".lean")
	}

	src, err := os.ReadFile(filepath.Join(fixture, "app", "PackageState.lean"))
	if err != nil {
		t.Fatal(err)
	}
	file := filepath.Join(work, "PackageState.lean")
	if err := os.WriteFile(file, src, 0o644); err != nil {
		t.Fatal(err)
	}
	run(file)
}

// TestCrossHeap runs functions that call methods of another package with a state (#1566), and
// computes one in a proof. Each of the two packages is a Lean module.
func TestCrossHeap(t *testing.T) {
	t.Parallel()
	lib, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	mod := t.TempDir()
	write := func(name, text string) {
		t.Helper()
		if err := os.MkdirAll(filepath.Dir(filepath.Join(mod, name)), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(mod, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", "module cross\n\ngo 1.24\n")
	for _, name := range []string{"lib/lib.go", "use/use.go"} {
		src, err := os.ReadFile(filepath.Join("testdata", "crossheap", name))
		if err != nil {
			t.Fatal(err)
		}
		write(name, strings.Replace(string(src), "github.com/kitproj/go2lean/internal/diff/testdata/crossheap/lib", "cross/lib", 1))
	}
	dep, err := translate.Dir(filepath.Join(mod, "lib"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	use, err := translate.Dir(filepath.Join(mod, "use"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	write("lib/lib_gen.lean", dep.Gen)
	write("use/use_gen.lean", use.Gen)
	toolchain, err := os.ReadFile(filepath.Join(lib, "lean-toolchain"))
	if err != nil {
		t.Fatal(err)
	}
	write("lean-toolchain", string(toolchain))
	write("lakefile.toml", fmt.Sprintf("name = \"cross\"\n\n[[require]]\nname = \"go2lean\"\npath = %q\n\n[[lean_lib]]\nname = \"Verify\"\nsrcDir = \".\"\nroots = [%q, %q]\n", filepath.ToSlash(lib), dep.GenModule, use.GenModule))
	build := exec.Command("lake", "build", dep.GenModule, use.GenModule)
	build.Dir = mod
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("lake build: %v\n%s", err, out)
	}
	const cases = 80
	r, err := Run(filepath.Join(mod, "use"), Options{LeanDir: mod, Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 4*cases || len(r.Failed)+len(r.Mismatches)+len(r.Unknown) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	// Two lists with one node: a write through m is a write of the node of l.
	write("check.lean", "import "+use.GenModule+`
open Go2Lean
example : (use.Shared 1 2 3).run' {} = .ok (2, 3, 3, 1, 1) := by rfl
`)
	check := exec.Command("lake", "env", "lean", "check.lean")
	check.Dir = mod
	if out, err := check.CombinedOutput(); err != nil {
		t.Errorf("check.lean: %v\n%s", err, out)
	}
}
