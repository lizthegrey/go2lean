package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// A declaration such as var _ I = (*T)(nil) is only for the compiler. One whose value runs
// code or can panic, and each other use of I, is translated or an error as before.
func TestBlankVar(t *testing.T) {
	for _, name := range []string{"use", "reject"} {
		dir := filepath.Join("testdata", "blankvar", name)
		var gen string
		res, err := Dir(dir, Options{})
		if err == nil {
			gen = res.Gen
		}
		golden.Check(t, dir, gen, err)
	}
}
