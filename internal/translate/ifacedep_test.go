package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestIfaceAcrossPackages translates the packages of testdata/ifacedep, which
// assert an any to an interface that an error type of another package
// implements (issue #1071). Run with -update to write the expected files.
func TestIfaceAcrossPackages(t *testing.T) {
	for _, name := range []string{"lib", "app", "both", "samename"} {
		t.Run(name, func(t *testing.T) {
			dir := filepath.Join("testdata", "ifacedep", name)
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}
