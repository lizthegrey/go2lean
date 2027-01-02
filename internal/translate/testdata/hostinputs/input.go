// Package hostinputs has calls that read or change the host (#1475). Each call
// on files, on the search path and on the stack is a new input. The environment,
// the number of processors and the version of Go have one value for the run.
package hostinputs

import (
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"runtime/debug"
	"syscall"
)

// HasSource uses Glob in an if statement, and drops the error.
func HasSource(dir string) bool {
	for _, p := range []string{"*.go", "*.py"} {
		if m, _ := filepath.Glob(filepath.Join(dir, p)); len(m) > 0 {
			return true
		}
	}
	return false
}

// Twice makes two calls with the same pattern, which are not equal.
func Twice() (int, error) {
	a, err := filepath.Glob("*.toml")
	if err != nil {
		return 0, err
	}
	b, _ := filepath.Glob("*.toml")
	a = append(a, b...)
	return len(a), nil
}

func Find(name string) (string, error) {
	p, err := exec.LookPath(name)
	if err != nil {
		return "", err
	}
	return filepath.Dir(p), nil
}

func Stack() string {
	return string(debug.Stack())
}

func Scratch(pattern string) error {
	dir, err := os.MkdirTemp("", pattern)
	if err != nil {
		return err
	}
	if err := os.Chmod(dir, 0o700); err != nil {
		return err
	}
	return os.RemoveAll(dir)
}

func First(names []string) (string, bool) {
	for _, n := range names {
		if v, ok := syscall.Getenv(n); ok {
			return v, true
		}
	}
	return "", false
}

// SameEnv compares the two functions that read a variable: always true.
//
//lean:ensures result
func SameEnv(name string) bool {
	a, ok := os.LookupEnv(name)
	b, found := syscall.Getenv(name)
	return a == b && ok == found
}

// SameHost compares two reads of values that do not change in a run.
//
//lean:ensures result
func SameHost() bool {
	return runtime.NumCPU() == runtime.NumCPU() && runtime.Version() == runtime.Version()
}
