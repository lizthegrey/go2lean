package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// Functions of the heap that run function values through another package (issue #1151), and
// functions that give them the memory of a package-level variable (issue #1351). Trusted
// functions that give away a function of another package (issue #1393).
// Run with -update to write the expected files.
func TestUnseenCodeDep(t *testing.T) {
	for _, pkg := range []string{"use", "ok", "state", "mem", "memok", "given", "givenok", "giventab", "filled"} {
		t.Run(pkg, func(t *testing.T) {
			dir := filepath.Join("testdata", "unseencodedep", pkg)
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}
