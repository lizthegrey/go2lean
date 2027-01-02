package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestHeapConvertDep checks conversions to a pointer to a //lean:heap type of another package
// (issue #1730). Run with -update to write the expected files.
func TestHeapConvertDep(t *testing.T) {
	for _, pkg := range []string{"use", "ok", "mid", "far", "farpart", "farok", "gen", "argsout"} {
		t.Run(pkg, func(t *testing.T) {
			dir := filepath.Join("testdata", "heapconvertdep", pkg)
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}
