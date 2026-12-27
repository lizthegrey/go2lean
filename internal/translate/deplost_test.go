package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestDepLost translates the packages of testdata/deplost (issue #1265): a
// trusted function gets the memory of a parameter back from a function of
// package hide, so a later write of one name is an error in package bad. In
// package ok the memory is new. Run with -update to write the expected files.
func TestDepLost(t *testing.T) {
	for _, pkg := range []string{"bad", "ok"} {
		t.Run(pkg, func(t *testing.T) {
			dir := filepath.Join("testdata", "deplost", pkg)
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}
