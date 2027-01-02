package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestSysDeps translates concurrent programs that call the functions of another
// package of the module. Run with -update to write the expected files.
func TestSysDeps(t *testing.T) {
	for _, pkg := range []string{"use", "reject"} {
		t.Run(pkg, func(t *testing.T) {
			dir := filepath.Join("testdata", "sysdeps", pkg)
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}
