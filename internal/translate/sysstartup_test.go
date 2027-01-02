package translate

import (
	"go/types"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestSystemStartup translates the commands of testdata/sysstartup: a
// //lean:system main is rejected if the code that Go runs before it can wait,
// panic, go on forever or start a goroutine (issue #1424). In ok it cannot, and
// in sys the //lean:system function is not main. Run with -update to write the
// expected files.
func TestSystemStartup(t *testing.T) {
	root := filepath.Join("testdata", "sysstartup")
	entries, err := os.ReadDir(root)
	if err != nil {
		t.Fatal(err)
	}
	for _, e := range entries {
		switch e.Name() {
		case "go.mod", "lib", "mid", "oklib", "other", "printer": // imported by the commands
			continue
		}
		t.Run(e.Name(), func(t *testing.T) {
			dir := filepath.Join(root, e.Name())
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}

// TestStartupUnread gives depStartup a package that go2lean cannot read, one
// that does not type-check, and one that is right. It fails closed.
func TestStartupUnread(t *testing.T) {
	for name, c := range map[string]struct {
		file, src string
		ok        bool
	}{
		"missing": {},
		"type":    {"a.go", "package a\n\nvar X int = \"x\"\n", false},
		"syntax":  {"a.go", "package a\n\nvar X = \n", false},
		"right":   {"a.go", "package a\n\nvar X = 1\n", true},
	} {
		t.Run(name, func(t *testing.T) {
			dir := t.TempDir()
			if c.file != "" {
				if err := os.WriteFile(filepath.Join(dir, c.file), []byte(c.src), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			tr := &translator{}
			tr.opts.exports = map[string]string{} // no imports
			if c.file != "" {
				tr.opts.goPackages = map[string]listedPackage{"example.com/a": {Dir: dir, GoFiles: []string{c.file}}}
			}
			why := tr.depStartup(types.NewPackage("example.com/a", "a"))
			if (why == "") != c.ok || !c.ok && !strings.Contains(why, "go2lean cannot read the package example.com/a") {
				t.Errorf("got %q", why)
			}
		})
	}
}
