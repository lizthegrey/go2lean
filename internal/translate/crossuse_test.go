package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// CrossUses finds each use of another package of the module, and says why its
// model does not have the declaration.
func TestCrossUses(t *testing.T) {
	mod := filepath.Join("..", "..", "cmd", "go2lean", "testdata", "multipkg")
	for dir, want := range map[string][]string{
		"b":           {"type a.Conn: a.go:7:6: unsupported: channels", "method a.Conn.N: a.go:13:9: it uses Conn"},
		"usegens":     {"type gens.Pair: ", "function gens.Swap: "},
		"usesreachok": {"function reach.Double: "},
		"gens":        nil,
	} {
		uses, err := CrossUses(filepath.Join(mod, dir), Options{})
		if err != nil {
			t.Fatal(err)
		}
		var got []string
		for _, u := range uses {
			got = append(got, u.Kind+" "+u.Name+": "+u.Why)
		}
		if len(want) == 0 && len(got) > 0 {
			t.Errorf("%s: uses %q, want none", dir, got)
		}
		for _, w := range want {
			found := false
			for _, g := range got {
				// A reason with no text must have no text.
				found = found || strings.HasPrefix(g, w) && (!strings.HasSuffix(w, ": ") || g == w)
			}
			if !found {
				t.Errorf("%s: no %q in %q", dir, w, got)
			}
		}
	}
}
