package diff

import (
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// A call that reads memory that a recovered panic lost is model unknown, also
// if the model panics on its stand-in and Go returns (issue #2041).
func TestLostMemoryIsUnknown(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	rep, err := Run(filepath.Join("testdata", "sharedlost"), Options{LeanDir: lean, Cases: 40, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("mismatch: %s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	stopped, returned := 0, 0
	for _, u := range rep.Unknown {
		name, _, _ := strings.Cut(u.Call, "(")
		switch {
		case name == "Index" && u.Go == "5" && u.Lean == "panic":
			stopped++
		case name == "Number" && u.Go == "7" && u.Lean == "0":
			returned++
		case (name == "Put" || name == "Result") && u.Go == u.Lean:
			// The results agree, but the model made the lost place.
		default:
			t.Errorf("unexpected unknown: %+v", u)
		}
		if !slices.ContainsFunc(u.Placeholders, func(p string) bool {
			return strings.HasPrefix(p, lostPlace) && strings.Contains(p, "sharedlost.Put.t.*")
		}) {
			t.Errorf("%s: placeholders %q do not name the lost place", u.Call, u.Placeholders)
		}
	}
	if stopped == 0 || returned == 0 {
		t.Errorf("unknown calls: %d of Index, %d of Number, want some of each", stopped, returned)
	}
}

// Lost memory explains a model that stops where Go returns, and nothing else
// about how a call ends.
func TestLostMemoryOutcomes(t *testing.T) {
	res, err := translate.Sources(map[string][]byte{"input.go": []byte("package p\n\nfunc F(n int) int { return n }\n")}, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	lost := lostPlace + "p.h.t.*.b"
	for _, c := range []struct {
		name, g, l, placeholder string
		unknown                 bool
	}{
		{"the model panics", "5", "panic", lost, true},
		{"the results differ", "5", "0", lost, true},
		{"Go panics", "panic", "0", lost, false},
		{"Go exits and the model panics", "exit 1", "panic", lost, false},
		{"the model panics after another stand-in", "5", "panic", "powValue", false},
		{"the model panics after nothing", "5", "panic", "", false},
	} {
		stderr := callMarker + "0\n"
		if c.placeholder != "" {
			stderr += placeholderLine + c.placeholder + "\n"
		}
		phs, inputs := placeholdersByCall(stderr, 1)
		calls := []call{{fn: res.Funcs[0], args: []value{{goLit: "0", leanLit: "0", show: "0"}}}}
		r := &Report{}
		r.compare(filepath.Join("..", "..", "lean"), res, nil, calls, map[int]string{0: c.g}, map[int]string{0: c.l}, nil, phs, inputs)
		if got := len(r.Unknown) == 1; got != c.unknown || len(r.Unknown)+len(r.Mismatches) != 1 {
			t.Errorf("%s: unknown %v, differences %v", c.name, r.Unknown, r.Mismatches)
		}
	}
}
