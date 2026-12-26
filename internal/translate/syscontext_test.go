package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestContextErrChanges translates concurrent programs that use an error of the
// package context, which another package of the program changes: one that the
// program imports, directly or not, or of another module, or one that imports
// the program (issue #1127). Run with -update to write the expected files.
func TestContextErrChanges(t *testing.T) {
	for _, pkg := range []string{"syscontextpkg/app", "syscontextpkg/deep", "syscontextpkg/far", "syscontextext/app"} {
		t.Run(pkg, func(t *testing.T) {
			dir := filepath.Join("testdata", filepath.FromSlash(pkg))
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}
