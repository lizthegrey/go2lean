package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// A method of an interface of another package can be any code: the state can change in a
// trusted function that calls one, but not in package quiet (issues #1713 and #1718).
func TestDepIface(t *testing.T) {
	for _, name := range []string{"use", "give", "later", "quiet"} {
		dir := filepath.Join("testdata", "depiface", name)
		res, err := Dir(dir, Options{})
		if err != nil {
			t.Fatal(err)
		}
		golden.Check(t, dir, res.Gen, nil)
	}
}
