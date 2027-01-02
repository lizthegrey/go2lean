package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestLineDirectives translates packages with //line and /*line directives (issue
// #1496). In race and block, one gives the unused function of a.go the name and the
// lines of h.go, and the error of h.go must stay. In lim, z.go takes those of a.go,
// and the error of z.go must not go to the unused function of a.go. In text, a string that has the
// text of a directive keeps its value. Run with -update to write the expected files.
func TestLineDirectives(t *testing.T) {
	for _, pkg := range []string{"race", "block", "lim", "text"} {
		t.Run(pkg, func(t *testing.T) {
			dir := filepath.Join("testdata", "linedirective", pkg)
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}

// TestNoLineDirectives checks that only the space of a directive changes.
func TestNoLineDirectives(t *testing.T) {
	for _, c := range []struct{ src, want string }{
		{"package p\n//line a.go:1\nvar x int\n", "package p\n//line\ta.go:1\nvar x int\n"},
		{"package p\nvar /*line a.go:1:2*/ x int\n", "package p\nvar /*line\ta.go:1:2*/ x int\n"},
		{"//line a.go:1\r\npackage p\n", "//line\ta.go:1\r\npackage p\n"},
		{"package p\nvar s = \"//line a.go:1\"\n", "package p\nvar s = \"//line a.go:1\"\n"},
		{"package p\nvar s = \"/line a.go:1\"\n//line z.go:1", "package p\nvar s = \"/line a.go:1\"\n//line\tz.go:1"},
		{"package p\nvar s = `\n//line a.go:1`\n", "package p\nvar s = `\n//line a.go:1`\n"},
		{"package p\n// a //line b\n//lines c\n//line", "package p\n// a //line b\n//lines c\n//line"},
	} {
		if got := string(noLineDirectives([]byte(c.src))); got != c.want {
			t.Errorf("noLineDirectives(%q) = %q, want %q", c.src, got, c.want)
		}
	}
}
