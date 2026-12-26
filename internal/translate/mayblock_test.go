package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestMayBlockAcrossPackages translates packages that call functions with
// //lean:may_block of another package (issue #1140): app has the directive on
// each caller, and bad does not.
func TestMayBlockAcrossPackages(t *testing.T) {
	for _, name := range []string{"app", "bad"} {
		dir := filepath.Join("testdata", "mayblockpkg", name)
		var gen string
		res, err := Dir(dir, Options{})
		if err == nil {
			gen = res.Gen
		}
		golden.Check(t, dir, gen, err)
	}
}
