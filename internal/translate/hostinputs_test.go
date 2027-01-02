package translate

import (
	"strings"
	"testing"
)

// TestHostInputErrors has the calls of the models of Host.lean that have no
// place for a new input, or that the model would give a wrong value (#1475).
func TestHostInputErrors(t *testing.T) {
	rejects := func(name, imp, body, want string) {
		t.Helper()
		src := "package p\nimport \"" + imp + "\"\n" + body + "\n"
		res, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
		if err == nil {
			t.Errorf("%s: accepted:\n%s", name, res.Gen)
		} else if !strings.Contains(err.Error(), want) {
			t.Errorf("%s: got the error %v, want %q", name, err, want)
		}
	}
	for _, c := range []struct{ imp, blank, call string }{
		{"path/filepath", "_, _", `filepath.Glob("*")`},
		{"os/exec", "_, _", `exec.LookPath("go")`},
		{"os", "_, _", `os.MkdirTemp("", "x")`},
		{"os", "_", `os.Chmod("a", 0o600)`},
		{"os", "_", `os.RemoveAll("a")`},
		{"runtime/debug", "_", `debug.Stack()`},
	} {
		use := c.blank + " = " + c.call
		rejects(c.call+" in init", c.imp, "func init() { "+use+" }", "reads an input")
		rejects(c.call+" in a function literal", c.imp, "func F() func() { return func() { "+use+" } }", "in a function literal")
		rejects(c.call+" in a package variable", c.imp, "var "+use, "input")
	}
	// The model has no state for the environment.
	rejects("syscall.Getenv after os.Setenv", `syscall"
import "os`, `func F() string { os.Setenv("A", "b"); v, _ := syscall.Getenv("A"); return v }`, "after os.Setenv")
	// The model does not have the mode, so a panic of the operand would be lost.
	rejects("a mode that is not a constant", "os",
		`func F(m []uint32) error { return os.Chmod("a", os.FileMode(m[0])) }`, "not a constant")
}
