package translate

import (
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"go/version"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

// TestNewerGo checks that a module that needs a newer Go than go2lean was
// built with is a clear error, before go list runs (#112).
func TestNewerGo(t *testing.T) {
	dir := filepath.Join("testdata", "newergo", "p")
	for name, f := range map[string]func() error{
		"Dir":   func() error { _, err := Dir(dir, Options{}); return err },
		"Needs": func() error { _, err := Needs(dir, Options{}); return err },
	} {
		err := f()
		if err == nil {
			t.Fatalf("%s: no error", name)
		}
		for _, want := range []string{"needs go1.999", "go.mod: go 1.999", "built with " + runtime.Version(), "go install github.com/kitproj/go2lean/cmd/go2lean@latest", "go tool go2lean"} {
			if !strings.Contains(err.Error(), want) {
				t.Errorf("%s: error %q has no %q", name, err, want)
			}
		}
	}
}

func TestGoModLines(t *testing.T) {
	for _, tc := range []struct{ in, v, what string }{
		{"module m\n\ngo 1.24\n", "go1.24", "go 1.24"},
		{"module m\n\ngo 1.24\n\ntoolchain go1.27.1 // pinned\n", "go1.27.1", "toolchain go1.27.1"},
		{"module m\n\ngo 1.27.0\ntoolchain go1.25.0\n", "go1.27.0", "go 1.27.0"},
		{"module m\n", "", ""},
	} {
		v, what := goModLines([]byte(tc.in))
		if v != tc.v || what != tc.what {
			t.Errorf("goModLines(%q) = %q, %q; want %q, %q", tc.in, v, what, tc.v, tc.what)
		}
	}
	dir := filepath.Join("testdata", "newergo", "p")
	if err := checkGoVersionOf(dir, "go1.999.0"); err != nil {
		t.Errorf("built with go1.999.0: %v", err)
	}
	if err := checkGoVersionOf(dir, "devel go1.30-abcdef"); err != nil {
		t.Errorf("a development build: %v", err)
	}
	if err := checkGoVersionOf(dir, "go1.24.7"); err == nil {
		t.Error("built with go1.24.7: no error")
	}
}

// TestGoVersionLang checks that only the language version (major.minor) is
// compared: the format of export data changes only between minor releases.
func TestGoVersionLang(t *testing.T) {
	for _, tc := range []struct {
		gomod, built string
		wantErr      bool
	}{
		{"module m\n\ngo 1.24\n\ntoolchain go1.24.9\n", "go1.24.7", false}, // a newer patch
		{"module m\n\ngo 1.24.9\n", "go1.24.7", false},
		{"module m\n\ngo 1.24\n", "go1.24.7", false},
		{"module m\n\ngo 1.24\n\ntoolchain go1.25.0\n", "go1.24.7", true}, // a newer minor
		{"module m\n\ngo 1.25rc1\n", "go1.24.7", true},
		{"module m\n\ngo 1.26\n", "go1.27.0", false},
	} {
		dir := t.TempDir()
		if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(tc.gomod), 0o644); err != nil {
			t.Fatal(err)
		}
		err := checkGoVersionOf(dir, tc.built)
		if (err != nil) != tc.wantErr {
			t.Errorf("%q, built with %s: error %v, want error %v", tc.gomod, tc.built, err, tc.wantErr)
		}
		if err != nil && !errors.Is(err, ErrNewerGo) {
			t.Errorf("%q: error %v is not ErrNewerGo", tc.gomod, err)
		}
	}
}

// panicImporter panics as the reader of export data does on the export
// data of a newer Go.
type panicImporter struct{}

func (panicImporter) Import(path string) (*types.Package, error) {
	panic(fmt.Errorf("cannot decode %q, export data version 4 is greater than maximum supported version 2", path))
}

// TestExportDataPanic checks that a panic of the reader of export data,
// which the comparison of versions can miss, is a clear error (#112).
func TestExportDataPanic(t *testing.T) {
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, "p.go", "package p\n\nimport \"strings\"\n\nvar _ = strings.ToUpper\n", 0)
	if err != nil {
		t.Fatal(err)
	}
	conf := &types.Config{Importer: panicImporter{}}
	_, err = checkTypes(conf, "p", fset, []*ast.File{f}, &types.Info{}, filepath.Join("testdata", "newergo", "p"))
	if err == nil {
		t.Fatal("no error")
	}
	for _, want := range []string{"export data version 4", "go1.999", "built with " + runtime.Version(), "go tool go2lean"} {
		if !strings.Contains(err.Error(), want) {
			t.Errorf("error %q has no %q", err, want)
		}
	}
	// Another panic is not hidden.
	conf.Importer = otherPanic{}
	defer func() {
		if r := recover(); r == nil || !errors.Is(r.(error), errOther) {
			t.Errorf("recover() = %v, want errOther", r)
		}
	}()
	checkTypes(conf, "p", fset, []*ast.File{f}, &types.Info{}, "")
}

var errOther = errors.New("other")

type otherPanic struct{}

func (otherPanic) Import(string) (*types.Package, error) { panic(errOther) }

// TestTargetNewValue checks that new(x) of a value x (Go 1.26), which is a
// pointer to a copy of x, is an error in a concurrent program, and that new(T)
// of a type is not. The model took each one for a pointer to a zero value. It
// needs go/types of Go 1.26: the unicode-target job of CI, which runs
// TestTarget with the target Go, does not skip it.
func TestTargetNewValue(t *testing.T) {
	if version.Compare(runtime.Version(), "go1.26") < 0 {
		t.Skipf("new(x) of a value needs Go 1.26, and this is %s", runtime.Version())
	}
	for _, tc := range []struct {
		body, wantErr string
	}{
		{"var wg sync.WaitGroup; wg.Add(1); p := new(wg); p.Wait()", "this expression"},
		{"var mu sync.Mutex; mu.Lock(); p := new(mu); p.Lock(); mu.Unlock()", "this expression"},
		{"var mu sync.RWMutex; mu.Lock(); p := new(mu); p.Lock(); mu.Unlock()", "this expression"},
		{"p := new(sync.WaitGroup{}); p.Wait()", "this expression"},
		{"p := new(S{n: 1}); if p.n == 1 { panic(1) }; p.mu.Lock()", "this value of a pointer to a struct"},
		{"p := new(sync.WaitGroup); p.Add(1); p.Done(); p.Wait()", ""},
		{"p := new(sync.Mutex); p.Lock(); p.Unlock()", ""},
		{"p := new((sync.RWMutex)); p.Lock(); p.Unlock()", ""},
		{"p := new(S); p.mu.Lock(); if p.n == 1 { panic(1) }", ""},
	} {
		dir := t.TempDir()
		src := "package p\n\nimport \"sync\"\n\ntype S struct {\n\tmu sync.Mutex\n\tn  int\n}\n\n//lean:system\nfunc F() { " + tc.body + " }\n"
		for name, text := range map[string]string{"go.mod": "module p\n\ngo 1.26\n", "p.go": src} {
			if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
				t.Fatal(err)
			}
		}
		_, err := Dir(dir, Options{})
		if tc.wantErr == "" && err != nil || tc.wantErr != "" && (err == nil || !strings.Contains(err.Error(), tc.wantErr)) {
			t.Errorf("%s: error = %v, want %q", tc.body, err, tc.wantErr)
		}
	}
}

// TestTargetNewValueSequential checks new(x) of a value x (Go 1.26) in
// sequential code (issue #954): an error in translated code, where the model
// had a pointer to a zero value, and a copy that holds the memory of x in the
// code that go2lean only reads. new(T) of a type is accepted.
func TestTargetNewValueSequential(t *testing.T) {
	if version.Compare(runtime.Version(), "go1.26") < 0 {
		t.Skipf("new(x) of a value needs Go 1.26, and this is %s", runtime.Version())
	}
	const isValue = "new(x) of a value x"
	for _, tc := range []struct {
		name, src, wantErr string
	}{
		{"variable", "//lean:ensures result == 0\nfunc F(x int) int { p := new(x); return *p }", isValue},
		{"literal", "type T struct{ n int }\n\nfunc G() int { p := new(T{n: 1}); return p.n }", isValue},
		{"call", "func two() int { return 2 }\n\nfunc F() int { return *new(two()) }", isValue},
		{"heap", "//lean:heap\ntype T struct{ n int }\n\nfunc F() int { p := new(T{n: 1}); return p.n }", isValue},
		{"bigint", "import \"math/big\"\n\nfunc F() string { a := big.NewInt(5); b := new(*a); b.Add(b, b); return a.String() }", isValue},
		{"type", "type T struct{ n int }\n\nfunc F() int { p, q := new(T), new((int)); return p.n + *q }", ""},
		{"heap type", "//lean:heap\ntype T struct{ n int }\n\nfunc F() int { p := new(T); return p.n }", ""},
		{"bigint type", "import \"math/big\"\n\nfunc F() string { b := new(big.Int); b.SetInt64(5); return b.String() }", ""},
		// The goroutine writes the memory of s after T returns.
		{"trusted", "//lean:trusted\n//lean:ensures true\nfunc T(s []int) { q := new(s); go func() { (*q)[0] = 7 }() }\n\nfunc F(s []int) { T(s) }", "(issue #906)"},
		// Logging calls Level, which changes N.
		{"registered", `import (
	"io"
	"log"
	"log/slog"
)

var N byte

type lv struct{}

func (lv) Level() slog.Level { N++; return 0 }

func Setup() {
	slog.SetDefault(slog.New(slog.NewTextHandler(io.Discard, new(slog.HandlerOptions{Level: lv{}}))))
}

//lean:may_panic
func F() byte { N = 0; log.Print("a"); return N }`, "code that the program registers"},
		// rec recovers t itself, and writes it.
		{"panic", `var t = []int{1}

//lean:may_panic
func trig() { panic(*new(any(t))) }

//lean:trusted
func rec() { defer func() { recover().([]int)[0] = 7 }(); trig() }

//lean:may_panic
func F() int { rec(); return t[0] }`, "a call that can panic with the memory of a package-level variable"},
	} {
		dir := t.TempDir()
		for name, text := range map[string]string{"go.mod": "module p\n\ngo 1.26\n", "p.go": "package p\n\n" + tc.src + "\n"} {
			if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
				t.Fatal(err)
			}
		}
		_, err := Dir(dir, Options{})
		if tc.wantErr == "" && err != nil || tc.wantErr != "" && (err == nil || !strings.Contains(err.Error(), tc.wantErr)) {
			t.Errorf("%s: error = %v, want %q", tc.name, err, tc.wantErr)
		}
	}
}
