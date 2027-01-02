package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestSysAliasPointer: a type of another package that is an alias of a pointer
// to a struct is the pointer type in a concurrent program (issue #1552).
func TestSysAliasPointer(t *testing.T) {
	dir := filepath.Join("testdata", "sysaliaspointer", "app")
	res, err := Dir(dir, Options{})
	gen := ""
	if err == nil {
		gen = res.Gen
	}
	golden.Check(t, dir, gen, err)
}
