package translate

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// Trusted functions that give a node to a function of another package, which can
// give back the address of a place in it (issue #1095). Run with -update to write the
// expected files.
func TestHeapNameDep(t *testing.T) {
	for _, pkg := range []string{"use", "opaque", "keep", "ok"} {
		t.Run(pkg, func(t *testing.T) {
			dir := filepath.Join("testdata", "heapnamedep", pkg)
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}

// TestHeapUnsafeDep checks that a write of plain memory as a node in another package
// gives the caller new memory (issue #1168).
func TestHeapUnsafeDep(t *testing.T) {
	dir := writeFiles(t, map[string]string{
		"go.mod": "module m\n\ngo 1.24\n",
		"dep/d.go": `package dep

import "unsafe"

//lean:heap
type P struct{ N int }

type Q struct{ N int }

func Raw(x *Q) { (*P)(unsafe.Pointer(x)).N = 40 }
`,
		"p/p.go": `package p

import "m/dep"

type Z struct{ N int }

//lean:trusted
//lean:ensures true
func T(z *Z) { dep.Raw((*dep.Q)(z)) }

//lean:may_panic
//lean:ensures true
func F() int { z := &Z{1}; T(z); return z.N }
`,
	})
	res, err := Dir(filepath.Join(dir, "p"), Options{})
	if err != nil {
		t.Fatal(err)
	}
	if want := "opaque T (z : (Option Z)) : (HeapM Mem) (Option Z)"; !strings.Contains(res.Gen, want) {
		t.Errorf("the model has no %q:\n%s", want, res.Gen)
	}
}
