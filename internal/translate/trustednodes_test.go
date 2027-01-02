package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// Trusted functions that reach a //lean:heap node of another package, other than by a call of a
// function of that package (issue #1876). Run with -update to write the expected files.
func TestTrustedNodesOfAnotherPackage(t *testing.T) {
	for _, name := range []string{"direct", "path", "library", "quiet", "third", "hidden", "number"} {
		t.Run(name, func(t *testing.T) {
			dir := filepath.Join("testdata", "trustednodes", name)
			res, err := Dir(dir, Options{})
			if err != nil {
				t.Fatal(err)
			}
			golden.Check(t, dir, res.Gen, nil)
		})
	}
}
