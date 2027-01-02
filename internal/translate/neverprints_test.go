package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// A value whose String method has an effect can go to code of another package that can
// neither print it nor keep it (neverPrints). It is an error where code can print it.
func TestNeverPrints(t *testing.T) {
	// Package keep has no model, for another reason. The check must see the calls of it too.
	allCrossErrors = true
	defer func() { allCrossErrors = false }()
	for _, name := range []string{"use", "trust", "state", "statenet", "ok"} {
		dir := filepath.Join("testdata", "neverprints", name)
		var gen string
		res, err := Dir(dir, Options{})
		if err == nil {
			gen = res.Gen
		}
		golden.Check(t, dir, gen, err)
	}
}
