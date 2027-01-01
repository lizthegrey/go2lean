package diff

import (
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// TestInputsDiffer checks issue #138: the model of an input does not give the
// same value for two calls with the same arguments. Each function of
// testdata/inputs reads an input two times, and its contract says that the
// two values are the same, which is false in Go. Before the fix, GoM had no
// state, so the two calls were one Lean term and such a proof went through
// (two time.Now() were equal, and readerRead r1 p = readerRead r2 p by rfl).
// Now each function runs in GoIO, and go_verify with the models unfolded
// cannot prove the contract. For SameWriteTo we allow a panic in the
// contract and separately prove safety when neither write panics.
func TestInputsDiffer(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	res, err := translate.Dir(filepath.Join("testdata", "inputs"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	models := "Std.timeNow, Std.timeSince, Std.readerRead, Std.readAt, Std.osReadFile, Std.osWriteFile, " +
		"Std.osOpen, Std.fileClose, Std.bufferWriteTo, Std.sliceIsNil, Std.sameFirst, Slice.withFirst, Std.poolGet, World.fresh, now, " +
		"Std.filepathGlob, Std.execLookPath, Std.debugStack, Std.osMkdirTemp, Std.osChmod, Std.osRemoveAll"
	var ok strings.Builder
	ok.WriteString(res.Gen)
	fmt.Fprintf(&ok, "\nnamespace %s\n", res.Namespace)
	want := map[string]bool{"SameNow": true, "SameSince": true, "SameRead": true, "SameFile": true, "SameClose": true, "SameNowCall": true, "SameWriteTo": true, "SameNil": true, "SameFirst": true, "SamePool": true,
		"SameGlob": true, "SameLookPath": true, "SameStack": true, "SameTemp": true, "SameRemoveAll": true}
	for _, fn := range res.Funcs {
		if !want[fn.Name] {
			continue
		}
		delete(want, fn.Name)
		if !fn.Input {
			t.Errorf("%s does not run in GoIO", fn.Name)
			continue
		}
		intro := ""
		if len(fn.Params) > 0 {
			intro = "  intro " + strings.Join(fn.Params, " ") + "\n"
		}
		binders := ""
		for _, p := range fn.Params {
			binders += " " + p
		}
		quant := ""
		if binders != "" {
			quant = "∀" + binders + ", "
		}
		pre := "fun _ => True"
		if fn.Name == "SameWriteTo" {
			pre = "fun s => Std.writerStop s.tick w = none ∧ Std.writerStop (s.tick + 1) w = none"
		}
		fmt.Fprintf(&ok, "\ntheorem %s.noPanic : %s⦃ %s ⦄ %s%s ⦃ fun _ _ => True ⦄ := by\n%s  go_verify [%s, %s]\n",
			fn.Name, quant, pre, fn.Name, binders, intro, fn.Name, models)
		// The contract (the two values are the same) has no proof.
		src := res.Gen + fmt.Sprintf("\nnamespace %s\n\ntheorem %s.same : %s.spec := by\n%s  go_verify [%s, %s]\n\nend %s\n",
			res.Namespace, fn.Name, fn.Name, intro, fn.Name, models, res.Namespace)
		out, err := runLeanFile(lean, src, false)
		if err == nil {
			t.Errorf("%s: Lean proved that the two inputs are the same:\n%s", fn.Name, out)
			continue
		}
		if !strings.Contains(out, "go_verify could not prove this condition") {
			t.Errorf("%s: Lean failed, but not in the proof:\n%s", fn.Name, out)
		}
	}
	for name := range want {
		t.Errorf("no function %s", name)
	}
	fmt.Fprintf(&ok, "\nend %s\n", res.Namespace)
	if out, err := runLeanFile(lean, ok.String(), false); err != nil {
		t.Errorf("Lean did not prove that the functions do not panic: %v\n%s", err, out)
	}
}

// TestHostValues proves the contracts of the values of the host that do not
// change in a run (#1475): two reads of the number of processors, the version of
// Go or a variable of the environment are equal, also by os.LookupEnv and
// syscall.Getenv. That number is positive in Go, and the model does not know it.
func TestHostValues(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	res, err := translate.Dir(filepath.Join("..", "translate", "testdata", "hostinputs"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	proof := func(body string) string {
		return res.Gen + "\nnamespace " + res.Namespace + "\n\n" + body + "\n\nend " + res.Namespace + "\n"
	}
	if out, err := runLeanFile(lean, proof(`theorem SameEnv.correct : SameEnv.spec := by
  intro name
  go_verify [SameEnv, Std.osLookupEnv]

theorem SameHost.correct : SameHost.spec := by
  go_verify [SameHost, Std.runtimeNumCPU, Std.runtimeVersion]`), false); err != nil {
		t.Errorf("Lean did not prove the contracts: %v\n%s", err, out)
	}
	out, err := runLeanFile(lean, proof(`theorem positive : ⦃ True ⦄ Std.runtimeNumCPU ⦃ fun r => 0 < r.toInt ⦄ := by
  go_verify [Std.runtimeNumCPU]`), false)
	if err == nil {
		t.Errorf("Lean proved that the number of processors is positive:\n%s", out)
	} else if !strings.Contains(out, "go_verify could not prove this condition") {
		t.Errorf("Lean failed, but not in the proof:\n%s", out)
	}
}
