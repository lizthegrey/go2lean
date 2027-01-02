package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestInterfaceOfAnotherPackage translates calls of the methods of interfaces of another package
// (issue #1856). Run with -update to write the expected files.
func TestInterfaceOfAnotherPackage(t *testing.T) {
	for _, name := range []string{"app", "reject"} {
		t.Run(name, func(t *testing.T) {
			dir := filepath.Join("testdata", "ifacepkg", name)
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}
