package translate

import (
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// contextErrPkgs are the packages of TestContextErrChanges. In syscontextother
// another package with the name context changes, so the program is translated.
var contextErrPkgs = []string{
	"syscontextpkg/app", "syscontextpkg/deep", "syscontextpkg/far", "syscontextext/app",
	"syscontextescape/app", "syscontextfile/app", "syscontextother/app",
}

// TestContextErrChanges translates concurrent programs that use an error of the
// package context, which another package of the program changes: one that the
// program imports, directly or not, or of another module, or one that imports
// the program (issue #1127). Run with -update to write the expected files.
func TestContextErrChanges(t *testing.T) {
	for _, pkg := range contextErrPkgs {
		t.Run(pkg, func(t *testing.T) {
			dir := filepath.Join("testdata", filepath.FromSlash(pkg))
			checkContextErrs(t, dir, dir)
		})
	}
}

// TestContextErrSpelling translates the same programs with other spellings of
// the import paths that end in context: the result is the same (issue #1356).
// The files are written here, since gofmt changes these spellings back.
func TestContextErrSpelling(t *testing.T) {
	for name, spell := range map[string]func(prefix string) string{
		"hex":     func(p string) string { return `"` + p + `con\x74ext"` },
		"octal":   func(p string) string { return `"` + p + `\143ontext"` },
		"unicode": func(p string) string { return `"` + p + `contex\u0074"` },
		"raw":     func(p string) string { return "`" + p + "context`" },
	} {
		for _, pkg := range contextErrPkgs {
			t.Run(name+"/"+pkg, func(t *testing.T) {
				mod, sub, _ := strings.Cut(pkg, "/")
				root, n := t.TempDir(), 0
				if err := os.CopyFS(root, os.DirFS(filepath.Join("testdata", mod))); err != nil {
					t.Fatal(err)
				}
				err := filepath.WalkDir(root, func(path string, d fs.DirEntry, err error) error {
					if err != nil || filepath.Ext(path) != ".go" {
						return err
					}
					src, err := os.ReadFile(path)
					if err != nil {
						return err
					}
					text := string(src)
					for _, prefix := range []string{"", "example.com/" + mod + "/"} {
						plain := `"` + prefix + `context"`
						n += strings.Count(text, plain)
						text = strings.ReplaceAll(text, plain, spell(prefix))
					}
					return os.WriteFile(path, []byte(text), 0o644)
				})
				if err != nil {
					t.Fatal(err)
				}
				if n < 2 {
					t.Fatalf("%d import paths have another spelling, want 2 or more", n)
				}
				checkContextErrs(t, filepath.Join(root, sub), filepath.Join("testdata", mod, sub))
			})
		}
	}
}

// checkContextErrs translates the package in dir and compares the result with
// the expected file in want.
func checkContextErrs(t *testing.T, dir, want string) {
	t.Helper()
	var gen string
	res, err := Dir(dir, Options{})
	if err == nil {
		gen = res.Gen
	}
	golden.Check(t, want, gen, err)
}
