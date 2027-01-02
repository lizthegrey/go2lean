package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// A trusted function can run a method of a caller that another package has in a variable: then the
// state is unknown after it (issue #1885). Run with -update to write the expected files.
func TestOutsideVar(t *testing.T) {
	for _, name := range []string{"node", "written", "assertion", "switched", "given", "namedcall", "genericcall", "rangecall", "state", "quiet"} {
		t.Run(name, func(t *testing.T) {
			dir := filepath.Join("testdata", "outsidevar", name)
			res, err := Dir(dir, Options{})
			if err != nil {
				t.Fatal(err)
			}
			golden.Check(t, dir, res.Gen, nil)
		})
	}
}
