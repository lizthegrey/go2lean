package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestWriterNilDep checks that a contract cannot compare an array of a struct of
// another package of the module, with an io.Writer in it (issue #1154).
func TestWriterNilDep(t *testing.T) {
	dir := filepath.Join("testdata", "writernildep", "app")
	res, err := Dir(dir, Options{})
	var gen string
	if err == nil {
		gen = res.Gen
	}
	golden.Check(t, dir, gen, err)
}
