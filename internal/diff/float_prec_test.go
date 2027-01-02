package diff

import (
	"fmt"
	"go/version"
	"math"
	"math/rand"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"testing"
)

// TestFloatFormatBounds compares panic behavior only. Successful text
// remains opaque. Never request an actual large allocation from Go.
func TestFloatFormatBounds(t *testing.T) {
	if strconv.IntSize != 64 {
		t.Skip("the model uses 64-bit int")
	}
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.Float
open Go2Lean

-- For an impossibly long padded result, no theorem may assume success.
example : Std.strconvFormatFloat 1.0 102 Int64.maxValue 64 =
    Std.extremeFormatFloat 1.0 102 Int64.maxValue 64 := by
  rfl

def checkFormat (bits : UInt64) (fmt : UInt8) (prec size : Int64) : IO Unit := do
  match Std.strconvFormatFloat (Float.ofBits bits) fmt prec size with
  | .ok _ => IO.println "return"
  | .error (.panic msg) => IO.println (if size == 32 || size == 64 then s!"panic {msg}" else "panic")
  | .error _ => throw (IO.userError "unexpected error")

-- AppendFloat checks bit size before any work with the precision.
example : Std.strconvAppendFloat (Slice.ofList [42]) 1.0 102 Int64.maxValue 64 =
    Std.extremeAppendFloat (Slice.ofList [42]) 1.0 102 Int64.maxValue 64 := by
  rfl

def checkAppend (fmt : UInt8) (prec size : Int64) : IO Unit := do
  match Std.strconvAppendFloat (Slice.ofList [42]) 1.25 fmt prec size with
  | .ok b => IO.println s!"prefix {b.data[0]!}"
  | .error (.panic _) => IO.println "panic"
  | .error _ => throw (IO.userError "unexpected error")

def main : IO Unit := do
`)
	var want []string
	check := func(x float64, fmtByte byte, prec, size int) {
		fmt.Fprintf(&src, "  checkFormat %d %d (%d) (%d)\n", math.Float64bits(x), fmtByte, prec, size)
		defer func() {
			if p := recover(); p != nil {
				if size != 32 && size != 64 {
					// Go 1.27 changed the text, and checks the size first.
					want = append(want, "panic")
					return
				}
				want = append(want, "panic "+strings.TrimPrefix(fmt.Sprint(p), "runtime error: "))
			}
		}()
		strconv.FormatFloat(x, fmtByte, prec, size)
		want = append(want, "return")
	}
	maxInt := int(^uint(0) >> 1)
	checkAppend := func(format byte, prec, size int) {
		fmt.Fprintf(&src, "  checkAppend %d (%d) (%d)\n", format, prec, size)
		defer func() {
			if recover() != nil {
				want = append(want, "panic")
			}
		}()
		b := strconv.AppendFloat([]byte{42}, 1.25, format, prec, size)
		want = append(want, fmt.Sprintf("prefix %d", b[0]))
	}
	for _, size := range []int{32, 64, 0, 16} {
		checkAppend('f', -1, size)
		checkAppend('f', 2, size)
		if size == 0 || size == 16 {
			checkAppend('f', maxInt-4, size)
		}
	}
	oldGo := version.Compare(runtime.Version(), "go1.26") < 0
	for _, size := range []int{32, 64, 0, 16} {
		check(1, 'g', -1, size)
		check(1, 'g', maxInt-4, size)
		check(1, 'g', maxInt-3, size) // prec+4 wraps, no padding
		check(math.Inf(1), 'f', maxInt, size)
		// digits++ wraps before formatting, and Go panics. From Go 1.26 it
		// writes zeros until the memory is full (32 and 64 are the valid sizes).
		if oldGo || size != 32 && size != 64 {
			check(1, 'e', maxInt, size)
			checkAppend('e', maxInt, size)
			checkAppend('E', maxInt, size)
		}
	}
	rng := rand.New(rand.NewSource(507))
	for range 12 {
		check(math.Float64frombits(rng.Uint64()), byte(rng.Intn(256)), maxInt-4-rng.Intn(1024), 64)
	}
	out, err := runLeanFile(lean, src.String(), true)
	if err != nil {
		t.Fatal(err)
	}
	var got []string
	for _, line := range strings.Split(strings.TrimSuffix(out, "\n"), "\n") {
		if line != "GO2LEAN-PLACEHOLDER formatFloatText" {
			got = append(got, line)
		}
	}
	if strings.Join(got, "\n") != strings.Join(want, "\n") {
		t.Errorf("Go %q, Lean %q", want, got)
	}
}

// TestFloatUnaryBits observes the values directly, including operations
// such as Abs, Ceil and NaN that examples/floats does not call.
func TestFloatUnaryBits(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src, want strings.Builder
	src.WriteString(`import Go2Lean.Float
open Go2Lean

def emit (m : GoM Float) : IO Unit := do
  let .ok x := m | throw (IO.userError "unexpected error")
  IO.println (if x.isNaN then "NaN" else toString x.toBits)

def checkUnary (b : UInt64) : IO Unit := do
  let x := Float.ofBits b
  emit (Std.mathAbs x)
  emit (Std.mathCeil x)
  emit (Std.mathFloor x)
  emit (Std.mathTrunc x)
  emit (Std.mathRound x)
  emit (Std.mathRoundToEven x)
  emit (Std.mathSqrt x)
  emit (Std.mathLogb x)

def main : IO Unit := do
  emit Std.mathNaN
`)
	fmt.Fprintln(&want, "NaN")
	check := func(x float64) {
		fmt.Fprintf(&src, "  checkUnary %d\n", math.Float64bits(x))
		for _, f := range []func(float64) float64{math.Abs, math.Ceil, math.Floor, math.Trunc, math.Round, math.RoundToEven, math.Sqrt, math.Logb} {
			if y := f(x); math.IsNaN(y) {
				fmt.Fprintln(&want, "NaN")
			} else {
				fmt.Fprintln(&want, math.Float64bits(y))
			}
		}
	}
	for _, x := range []float64{0, math.SmallestNonzeroFloat64, 0.5, 1.5, 2.5, math.MaxFloat64, math.Inf(1), math.NaN()} {
		check(x)
		check(-x)
	}
	rng := rand.New(rand.NewSource(503))
	for range 32 {
		check(math.Float64frombits(rng.Uint64()))
	}
	got, err := runLeanFile(lean, src.String(), true)
	if err != nil {
		t.Fatal(err)
	}
	if got != want.String() {
		t.Errorf("Go %q, Lean %q", want.String(), got)
	}
}
