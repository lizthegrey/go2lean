package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestEmbedImported calls the methods that a struct of another package gets from
// its embedded pointer: x.M() is x.S.M() if this package can name S (issue #1630).
func TestEmbedImported(t *testing.T) {
	const dep = "package dep\n\ntype S struct{ N int }\n\nfunc (s *S) Get() int { if s == nil { return 7 }; return s.N }\n\nfunc (s *S) Set(n int) { if s != nil { s.N = n } }\n\nfunc (s S) Val() int { return s.N }\n\ntype s struct{ n int }\n\nfunc (x *s) Get() int { return 1 }\n\nfunc (x *s) Set(n int) { if x != nil { x.n = n } }\n\nfunc (x s) Val() int { return x.n }\n\ntype T struct{ *S; K int }\n\ntype H struct{ *s; K int }\n"
	const hidden = "promoted from an embedded field that this package cannot name"
	for code, want := range map[string]string{
		"func A(t dep.T) int { return t.Get() }":                                  "dep.S.Get t.S",
		"//lean:requires t.S != nil\nfunc A(t dep.T) int { return t.Val() }":      "dep.S.Val (← Ptr.get t.S)",
		"//lean:requires t != nil\nfunc A(t *dep.T) int { t.Set(1); return t.N }": "dep.S.Set",
		"func A(t *dep.H) int { return t.Get() }":                                 hidden,
		"func A(t dep.T) int { return dep.T.Val(t) }":                             "a method expression of the promoted method Val",
		"func A(t *dep.H) { t.Set(1) }":                                           hidden,
		"func A(t *dep.H) { defer t.Get() }":                                      hidden,
		"func A(t *dep.H) int { return t.Get() + 1 }":                             hidden,
	} {
		dir := writeFiles(t, map[string]string{"go.mod": "module m\n\ngo 1.24\n", "dep/dep.go": dep, "p/p.go": "package p\n\nimport \"m/dep\"\n\n//lean:ensures true\n" + code + "\n"})
		res, err := Dir(filepath.Join(dir, "p"), Options{})
		got := ""
		if err != nil {
			got = err.Error()
		} else {
			got = res.Gen
		}
		if !strings.Contains(got, want) || (err != nil) != !strings.HasPrefix(want, "dep.") {
			t.Errorf("%s: want %q, got %s", code, want, got)
		}
	}
}
