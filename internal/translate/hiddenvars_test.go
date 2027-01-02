package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// A trusted function can read a variable of another package that no model has: it is an input
// (issues #1891, #1897, #1898). Run with -update to write the expected files.
func TestHiddenVars(t *testing.T) {
	for _, name := range []string{"input", "known", "state", "world", "own", "beyond", "user", "given"} {
		t.Run(name, func(t *testing.T) {
			dir := filepath.Join("testdata", "hiddenvars", name)
			res, err := Dir(dir, Options{})
			gen := ""
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}
