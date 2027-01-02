package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestDepLost translates the packages of testdata/deplost (issue #1265): a
// trusted function gets the memory of a parameter back from a function of
// package hide, so a later write of one name is an error in package bad. In
// package ok the memory is new. Run with -update to write the expected files.
func TestDepLost(t *testing.T) {
	for _, pkg := range []string{"bad", "ok"} {
		t.Run(pkg, func(t *testing.T) {
			dir := filepath.Join("testdata", "deplost", pkg)
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}

// TestDepAsm translates the packages of testdata/depasm: q leaves out a function
// that calls its assembly, so go2lean accepts q on its own, and not package bad,
// whose init function can reach that function.
func TestDepAsm(t *testing.T) {
	for _, pkg := range []string{"bad", "q"} {
		t.Run(pkg, func(t *testing.T) {
			dir := filepath.Join("testdata", "depasm", pkg)
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}

// TestDepReads translates the packages of testdata/depreads: package p reaches the
// assembly of package q, which has a //lean:reads line, in a trusted function and in a
// function value, package r in an init function and a first value, and package s gives it
// a package-level variable. These are errors. Package f has an exported method that puts
// an argument in a //lean:reads field. Package w calls it, and package g calls it in a
// trusted function, package wreject writes the memory while the field can be read, and
// package wheap has nodes, which are errors.
func TestDepReads(t *testing.T) {
	for _, pkg := range []string{"p", "q", "r", "s", "f", "g", "w", "wreject", "wheap"} {
		t.Run(pkg, func(t *testing.T) {
			dir := filepath.Join("testdata", "depreads", pkg)
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}
