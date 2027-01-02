package diff

import (
	"cmp"
	"fmt"
	"path/filepath"
	"slices"
	"sort"
	"strings"
	"testing"
)

func TestFuncValues(t *testing.T) {
	t.Parallel()
	const cases = 16
	r, err := Run(filepath.Join("testdata", "funcvalues"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 6*cases || len(r.Failed)+len(r.Skipped)+len(r.Mismatches) != 0 || len(r.Unknown) != 2*cases {
		t.Fatalf("unexpected results: %+v", r)
	}
	for _, u := range r.Unknown {
		if !strings.HasPrefix(u.Call, "Ties") || !slices.Contains(u.Placeholders, "unstableOrder") || u.Go == "panic" || u.Lean == "panic" {
			t.Errorf("unexpected unknown: %+v", u)
		}
	}
	for _, name := range []string{"sortSliceStable", "slicesSortStableFunc", "sortSearch", "slicesIndexFunc", "slicesContainsFunc", "slicesDeleteFunc"} {
		if c := r.Coverage["Std."+name]; c == nil || c.Compared < cases {
			t.Errorf("%s: expected at least %d comparisons, got %+v", name, cases, c)
		}
	}
}

// A comparator may panic on pairs Go never compares (#668).
func TestPartialSortComparators(t *testing.T) {
	t.Parallel()
	dir, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var source strings.Builder
	source.WriteString(`import Go2Lean.Funcs
open Go2Lean

def input : Slice Int64 := .ofList [1, 2]

def compareDescending (panicOnSelf : Bool) (x y : Int64) : GoM GoInt :=
  if (x == y) == panicOnSelf then .error (.panic "comparison")
  else pure (if y < x then -1 else if x < y then 1 else 0)

def less (panicOnSelf : Bool) (x y : Int64) : GoM Bool := do
  let c ← compareDescending panicOnSelf x y
  return c < 0

def checkWitness (result : GoM (Slice Int64)) : IO Unit :=
  match result with
  | .ok s => unless s.data == input.data do throw (IO.userError "changed sort witness")
  | .error _ => throw (IO.userError "sort witness failed")
`)
	for _, op := range []struct {
		name, leanCmp string
		sort          func([]int, func(int, int) int)
	}{
		{"sortSlice", "less", func(a []int, cmp func(int, int) int) {
			sort.Slice(a, func(i, j int) bool { return cmp(a[i], a[j]) < 0 })
		}},
		{"sortSliceStable", "less", func(a []int, cmp func(int, int) int) {
			sort.SliceStable(a, func(i, j int) bool { return cmp(a[i], a[j]) < 0 })
		}},
		{"slicesSortFunc", "compareDescending", slices.SortFunc[[]int, int]},
		{"slicesSortStableFunc", "compareDescending", slices.SortStableFunc[[]int, int]},
	} {
		for _, panicOnSelf := range []bool{true, false} {
			a := []int{1, 2}
			recovered := func() (p any) {
				defer func() { p = recover() }()
				op.sort(a, func(x, y int) int {
					if (x == y) == panicOnSelf {
						panic("comparison")
					}
					return cmp.Compare(y, x)
				})
				return nil
			}()
			if panicOnSelf {
				if recovered != nil || !slices.Equal(a, []int{2, 1}) {
					t.Errorf("%s with self-comparison panic: slice %v, recovered %v", op.name, a, recovered)
				}
			} else if recovered != "comparison" {
				t.Errorf("%s with distinct-pair panic: recovered %v", op.name, recovered)
			}

			call := fmt.Sprintf("Std.%s input (%s %t)", op.name, op.leanCmp, panicOnSelf)
			fmt.Fprintf(&source, `
example : True := by
  fail_if_success
    have : ∃ e, %s = .error e := ⟨_, rfl⟩
  fail_if_success
    have : ∃ s, %s = .ok s := ⟨_, rfl⟩
  trivial

#eval checkWitness (%s)
`, call, call, call)
		}
	}
	out, err := runLeanFile(dir, source.String(), false)
	if err != nil {
		t.Fatalf("partial sort: %v\n%s", err, out)
	}
	if strings.Count(out, "GO2LEAN-PLACEHOLDER partialSort\n") != 8 {
		t.Fatalf("expected the partial sort placeholder for all eight calls:\n%s", out)
	}
}

// The two entry points used to be definitionally equal, so unfolding
// bypassed the weaker specification and proved a false tie order (#521).
func TestUnstableSortOpaque(t *testing.T) {
	t.Parallel()
	dir, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	const source = `import Go2Lean.Funcs
open Go2Lean

example (s : Slice Int64) (lt : Int64 → Int64 → GoM Bool)
    (cmp : Int64 → Int64 → GoM GoInt) : True := by
  fail_if_success
    have : Std.sortSlice s lt = Std.sortSliceStable s lt := by rfl
  fail_if_success
    have : Std.slicesSortFunc s cmp = Std.slicesSortStableFunc s cmp := by rfl
  trivial
`
	if out, err := runLeanFile(dir, source, false); err != nil {
		t.Fatalf("opaque sort: %v\n%s", err, out)
	}
}

// Go's stable sorts give the stable sorted permutation only for a strict weak
// order. For another comparator that returns, a proof must not get the result
// of the merge sort of the model (#1743).
func TestStableSortNotAnOrder(t *testing.T) {
	t.Parallel()
	dir, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	// 1 < 2, 2 < 3 and 3 < 1. The merge sort of the model gives [3, 1, 2].
	a := []int{1, 2, 3}
	sort.SliceStable(a, func(i, j int) bool { return a[i]%3+1 == a[j] })
	b := []int{1, 2, 3}
	slices.SortStableFunc(b, func(x, y int) int {
		if x%3+1 == y {
			return -1
		}
		return 1
	})
	if want := []int{1, 2, 3}; !slices.Equal(a, want) || !slices.Equal(b, want) {
		t.Fatalf("Go gives %v and %v, want %v", a, b, want)
	}
	const source = `import Go2Lean.Funcs
open Go2Lean

def cyclic (x y : Int64) : GoM Bool := pure (decide (x % 3 + 1 = y))
def byParity (x y : Int64) : GoM Bool := pure (decide (x % 2 < y % 2))
def input : Slice Int64 := .ofList [1, 2, 3]

theorem merged : input.data.toList.mergeSort (Std.leOf cyclic) = [3, 1, 2] := by
  have a : Std.leOf cyclic 1 2 = true := by decide
  have b : Std.leOf cyclic 1 3 = false := by decide
  simp [input, Slice.ofList, List.mergeSort, List.MergeSort.Internal.splitInTwo, a, b]

example : True := by
  fail_if_success
    have : Std.sortSliceStable input cyclic =
        pure ⟨(input.data.toList.mergeSort (Std.leOf cyclic)).toArray, by rw [merged]; decide⟩ := by rfl
  trivial

-- For an order, a proof still has the one result.
example (a : Slice Int64) (lt : Int64 → Int64 → GoM Bool)
    (h : Std.IsSWO (fun x y => Std.ltb lt x y = true)) :
    (Std.stableResult a lt).val = a.data.toList.mergeSort (Std.leOf lt) :=
  (Std.stableResult a lt).property.2 h

#eval (Std.sortSliceStable input cyclic).toOption.map (·.data.size)
#eval (Std.sortSliceStable (.ofList [5, 2, 4, 3, 1, 6, 8, 7, 9, 10, 12, 11, 13, 14]) byParity).toOption.map (·.data.toList)
`
	out, err := runLeanFile(dir, source, false)
	if err != nil {
		t.Fatalf("stable sort: %v\n%s", err, out)
	}
	// The run without an order is a stand-in, and the other one is exact, also
	// for more than 12 elements.
	if n := strings.Count(out, "GO2LEAN-PLACEHOLDER stableOrder\n"); n != 1 {
		t.Errorf("%d placeholders, want 1:\n%s", n, out)
	}
	if want := "[2, 4, 6, 8, 10, 12, 14, 5, 3, 1, 7, 9, 11, 13]"; !strings.Contains(out, want) {
		t.Errorf("the sort by parity is not %s:\n%s", want, out)
	}
}
