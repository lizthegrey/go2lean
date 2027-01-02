package diff

import (
	"slices"
	"strings"
	"testing"
)

// TestStateAfterUnknown runs a package that keeps a value that the model does not
// know in its state (issue #866). The calls after it have another state than in
// Go: they are not differences, and run-diff runs them again from a new state. A
// wrong model of such a call is still a difference.
func TestStateAfterUnknown(t *testing.T) {
	t.Parallel()
	opts := Options{LeanDir: needLean(t), Cases: 12, Seed: 1}
	r, err := Run("testdata/statelate", opts)
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Mismatches)+len(r.Failed) != 0 {
		t.Errorf("differences: %+v", r.Mismatches)
	}
	if r.Calls != 7*12 {
		t.Errorf("%d calls, want %d", r.Calls, 7*12)
	}
	late := 0
	for _, u := range r.Unknown {
		if strings.HasPrefix(u.Call, "Erf(") {
			continue
		}
		late++
		if !slices.Equal(u.Placeholders, []string{"the state after erfValue"}) {
			t.Errorf("%s: %v, want the state after erfValue", u.Call, u.Placeholders)
		}
	}
	if late == 0 || !r.afterUnknown {
		t.Errorf("no call had another state: %+v", r.Unknown)
	}

	opts.Defect = "lt-as-le"
	r, err = Run("testdata/statelate", opts)
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Mismatches) == 0 {
		t.Errorf("a wrong < in the model is no difference: %+v", r.Unknown)
	}
	less := 0
	for _, m := range r.Mismatches {
		if strings.HasPrefix(m.Call, "Less(") && m.Lean == "panic" {
			less++ // each one, also after a call of Erf
			continue
		}
		// Below is wrong too, and the wrong panic of Less gives a new state in the
		// model only, which Get, Below and Panic show.
		if strings.HasPrefix(m.Call, "Last(") || strings.HasPrefix(m.Call, "Erf(") || strings.HasPrefix(m.Call, "Add(") {
			t.Errorf("a difference in %+v", m)
		}
	}
	if less != 12 {
		t.Errorf("%d calls of Less differ, want 12: %+v", less, r.Mismatches)
	}
}

// TestStateOfClock runs a package that stores the clock in its state, which is not a
// difference in a later call, and a function with a wrong model that does not read it:
// its difference does not move to unknown (issue #866).
func TestStateOfClock(t *testing.T) {
	t.Parallel()
	opts := Options{LeanDir: needLean(t), Cases: 12, Seed: 1}
	r, err := Run("testdata/stateclock", opts)
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Mismatches)+len(r.Failed) != 0 {
		t.Errorf("differences: %+v", r.Mismatches)
	}
	for _, f := range []string{"At", "Copied"} {
		if !slices.ContainsFunc(r.Unknown, func(u Unknown) bool {
			return u.Call == f+"()" && slices.Equal(u.Placeholders, []string{"the state after nowTime"})
		}) {
			t.Errorf("no call of %s has the clock in its state: %+v", f, r.Unknown)
		}
	}

	opts.Defect = "lt-as-le"
	r, err = Run("testdata/stateclock", opts)
	if err != nil {
		t.Fatal(err)
	}
	less := 0
	for _, m := range r.Mismatches {
		if !strings.HasPrefix(m.Call, "Less(") {
			t.Errorf("a difference in %+v", m)
			continue
		}
		less++
	}
	if less == 0 {
		t.Errorf("a wrong < in the model is no difference: %+v", r.Unknown)
	}
	for _, u := range r.Unknown {
		if strings.HasPrefix(u.Call, "Less(") || strings.HasPrefix(u.Call, "Inc(") {
			t.Errorf("%s reads nothing unknown: %+v", u.Call, u)
		}
	}
}

// TestStateAfterStop runs a package where the model stops and Go returns, so that all of the
// state differs in later calls (issue #866).
func TestStateAfterStop(t *testing.T) {
	t.Parallel()
	r, err := Run("testdata/statestop", Options{LeanDir: needLean(t), Cases: 12, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Mismatches)+len(r.Failed) != 0 {
		t.Errorf("differences: %+v", r.Mismatches)
	}
	for _, f := range []string{"Count", "Cuts"} {
		if !slices.ContainsFunc(r.Unknown, func(u Unknown) bool {
			return u.Call == f+"()" && slices.Equal(u.Placeholders, []string{"the state after " + sliceCapacity})
		}) {
			t.Errorf("no call of %s has another state: %+v", f, r.Unknown)
		}
	}
}
