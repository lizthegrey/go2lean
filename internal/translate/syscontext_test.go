package translate

import (
	"go/ast"
	"go/build/constraint"
	"go/parser"
	"go/token"
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// contextErrPkgs are the packages of TestContextErrChanges. In syscontextother
// another package with the name context changes, so the program is translated.
var contextErrPkgs = []string{
	"syscontextpkg/app", "syscontextpkg/deep", "syscontextpkg/far", "syscontextext/app",
	"syscontextescape/app", "syscontextfile/app", "syscontextother/app",
	"syscontextmain/app",
}

// outsideErrPkgs are more packages of TestContextErrChanges. As in
// syscontextmain, main imports a package of another module, which app does not
// (issue #1365): it changes context.Canceled through a third module or for one
// build tag, go2lean cannot read it, or it is right (syscontextmainok).
var outsideErrPkgs = []string{
	"syscontextmaindeep/app", "syscontextmaintag/app", "syscontextmaingone/app", "syscontextmainok/app",
	// The other module has a path with no dot, or it has no such package, so that
	// no build has main (issue #1512).
	"syscontextmainevil/app", "syscontextmainmissing/app",
	// The import is in a file that a build constraint leaves out (issue #1477).
	"syscontexttagged/app", "syscontextplatform/app", "syscontexttool/app", "syscontextnottag/app",
}

// TestContextErrChanges translates concurrent programs that use an error of the
// package context, which another package of the program changes: one that the
// program imports, directly or not, or of another module, or one that imports
// the program (issue #1127). Run with -update to write the expected files.
func TestContextErrChanges(t *testing.T) {
	for _, pkg := range slices.Concat(contextErrPkgs, outsideErrPkgs) {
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

// TestOutsideModMod checks GOFLAGS=-mod=mod, with which the go command adds a
// module to go.mod for an import that no module has. go2lean does not change
// go.mod, and rejects the program, since go build can find the package (issue
// #1365).
func TestOutsideModMod(t *testing.T) {
	t.Setenv("GOFLAGS", "-mod=mod")
	t.Setenv("GOPROXY", "off")
	for name, replace := range map[string]string{"replaced": "\nreplace example.com/other => ./other\n", "missing": ""} {
		t.Run(name, func(t *testing.T) {
			root := t.TempDir()
			if err := os.CopyFS(root, os.DirFS(filepath.Join("testdata", "syscontextmain"))); err != nil {
				t.Fatal(err)
			}
			mod := "module example.com/syscontextmain\n\ngo 1.24\n" + replace
			file := filepath.Join(root, "go.mod")
			if err := os.WriteFile(file, []byte(mod), 0o644); err != nil {
				t.Fatal(err)
			}
			if _, err := Dir(filepath.Join(root, "app"), Options{}); err == nil || !strings.Contains(err.Error(), "example.com/other, which a file of the module imports, directly or not, and which go2lean cannot read") {
				t.Errorf("got the error %v", err)
			}
			if got, err := os.ReadFile(file); err != nil || string(got) != mod {
				t.Errorf("go.mod is now %q (%v)", got, err)
			}
		})
	}
}

// TestOutsideBadMod gives findOutside a go.mod that the go command cannot use:
// nothing is known of the packages of other modules then, so they count as
// unread.
func TestOutsideBadMod(t *testing.T) {
	root := t.TempDir()
	if err := os.WriteFile(filepath.Join(root, "go.mod"), []byte("module example.com/m\n\ngo 1.24\n\nrequire (\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	f, err := parser.ParseFile(token.NewFileSet(), "main.go", "package main\n\nimport _ \"example.com/other\"\n", 0)
	if err != nil {
		t.Fatal(err)
	}
	out := findOutside(root, []*ast.File{f}, "")
	if out.unread == "" || out.failed != out.unread {
		t.Errorf("unread = %q, failed = %q, want one reason in both", out.unread, out.failed)
	}
}

// TestOutsideSession translates two packages of one module, and one of another
// module, in one session: each gets the files of its own module.
func TestOutsideSession(t *testing.T) {
	s := NewSession()
	for _, c := range []struct {
		dir  string
		want bool
	}{{"syscontextmaintwo/app", true}, {"syscontextmainok/app", false}, {"syscontextmaintwo/second", true}} {
		_, err := Dir(filepath.Join("testdata", filepath.FromSlash(c.dir)), Options{Session: s})
		if got := err != nil && strings.Contains(err.Error(), "example.com/other, which a file of the module imports, directly or not, and which changes context.Canceled"); got != c.want {
			t.Errorf("%s: the write in the other module is found: %t, want %t (%v)", c.dir, got, c.want, err)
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

// TestCanBuild checks which build constraints a build without the tag ignore can
// have.
func TestCanBuild(t *testing.T) {
	for line, want := range map[string]bool{
		"ignore": false, "ignore && linux": false, "ignore && !linux": false, "!linux && ignore": false,
		"!ignore": true, "linux": true, "!linux": true, "ignore || !linux": true, "ignore || (a && !b)": true,
		"!(ignore || a)": true, "!(ignore && a)": true, "!(!ignore)": false, "(ignore || a) && !b": true,
	} {
		x, err := constraint.Parse("//go:build " + line)
		if err != nil {
			t.Fatal(err)
		}
		if got := canBuild(x, true); got != want {
			t.Errorf("canBuild(%s) = %t, want %t", line, got, want)
		}
	}
}
