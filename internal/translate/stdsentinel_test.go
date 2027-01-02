package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestStdSentinelWrites translates packages that use an error variable of the
// standard library, or a function that gives one, in a program that changes one
// (issue #1184): in a package that it imports, in one that imports it, or in one
// of another module that only main imports, also by a file with a build tag. In stdsentinel/none no error of the
// standard library is used, in stdsentinel/apart no package imports it and the
// one with the write, and in stdsentinelok the variable that changes is
// another one with the same name. Run with -update to write the expected files.
func TestStdSentinelWrites(t *testing.T) {
	for _, pkg := range []string{
		"stdsentinel/imp", "stdsentinel/read", "stdsentinel/contract", "stdsentinel/none", "stdsentinel/apart",
		"stdsentinel/isnotexist", "stdsentinel/scan",
		"stdsentinelmain/app", "stdsentineltagged/app", "stdsentinelok/app",
	} {
		t.Run(pkg, func(t *testing.T) {
			dir := filepath.Join("testdata", filepath.FromSlash(pkg))
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}
