package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestInterfaceMethodsOfAnotherPackage translates a type with the methods of an interface of
// another package, which share memory (issue #1566). Run with -update to write the expected file.
func TestInterfaceMethodsOfAnotherPackage(t *testing.T) {
	dir := filepath.Join("testdata", "ifacepointerpkg", "app")
	var gen string
	res, err := Dir(dir, Options{})
	if err == nil {
		gen = res.Gen
	}
	golden.Check(t, dir, gen, err)
}
