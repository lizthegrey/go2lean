package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestCrossHeap checks calls of functions and methods that use the state of another package
// (issue #1566). Run with -update to write the expected files.
func TestCrossHeap(t *testing.T) {
	for _, pkg := range []string{"use", "reject"} {
		t.Run(pkg, func(t *testing.T) {
			dir := filepath.Join("testdata", "crossheap", pkg)
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}
