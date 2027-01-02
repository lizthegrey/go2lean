package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestPanicOrderAcrossPackages translates testdata/panicorderpkg/app, whose functions call
// functions of the package lib that need not return, or that have an operand that can panic
// before such a call (issue #1855). Run with -update to write the expected file.
func TestPanicOrderAcrossPackages(t *testing.T) {
	dir := filepath.Join("testdata", "panicorderpkg", "app")
	var gen string
	res, err := Dir(dir, Options{})
	if err == nil {
		gen = res.Gen
	}
	golden.Check(t, dir, gen, err)
}
