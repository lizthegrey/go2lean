package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// A function of another package can call a method of the program through the library,
// such as MarshalJSON through json.Marshal (issue #1667).
func TestCrossMethods(t *testing.T) {
	for _, name := range []string{"use", "chain", "ok"} {
		dir := filepath.Join("testdata", "crossmethods", name)
		var gen string
		res, err := Dir(dir, Options{})
		if err == nil {
			gen = res.Gen
		}
		golden.Check(t, dir, gen, err)
	}
}
