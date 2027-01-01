package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestDepGeneric translates a package that uses instances of a generic
// struct of another package (issue #146). Run with -update to write the
// expected file.
func TestDepGeneric(t *testing.T) {
	dir := filepath.Join("testdata", "depgeneric", "usegens")
	var gen string
	res, err := Dir(dir, Options{})
	if err == nil {
		gen = res.Gen
	}
	golden.Check(t, dir, gen, err)
}

// The methods of the generic types of another package give their writes to the
// caller too (issue #955).
func TestDepGenericWrite(t *testing.T) {
	dir := filepath.Join("testdata", "genericwrite", "use")
	var gen string
	res, err := Dir(dir, Options{})
	if err == nil {
		gen = res.Gen
	}
	golden.Check(t, dir, gen, err)
}

// A call of a generic function with a union constraint in another package uses
// the name of the instance, as a call in its own package does.
func TestDepUnionInstance(t *testing.T) {
	dir := filepath.Join("testdata", "unioncross", "use")
	var gen string
	res, err := Dir(dir, Options{})
	if err == nil {
		gen = res.Gen
	}
	golden.Check(t, dir, gen, err)
}

// A package can use instances of the generic named types of another package that
// are not structs, with the rules of the types that they name.
func TestDepGenericNamed(t *testing.T) {
	for _, name := range []string{"use", "reject"} {
		dir := filepath.Join("testdata", "depgenericnamed", name)
		var gen string
		res, err := Dir(dir, Options{})
		if err == nil {
			gen = res.Gen
		}
		golden.Check(t, dir, gen, err)
	}
}

// An any can cross packages (issue #1618). A type of another package is unknown for an
// assertion to an interface, and the checks of memory and of String methods see it.
func TestAnyCrosses(t *testing.T) {
	for _, name := range []string{"ok", "crosses", "known", "unknown", "usemem", "useshow", "chain", "useenc", "nowrite"} {
		dir := filepath.Join("testdata", "anycross", name)
		var gen string
		res, err := Dir(dir, Options{})
		if err == nil {
			gen = res.Gen
		}
		golden.Check(t, dir, gen, err)
	}
}

// The form of a type in an any has the import path of its own package.
func TestAnyFormDep(t *testing.T) {
	dir := filepath.Join("testdata", "anyform", "use")
	var gen string
	res, err := Dir(dir, Options{})
	if err == nil {
		gen = res.Gen
	}
	golden.Check(t, dir, gen, err)
}
