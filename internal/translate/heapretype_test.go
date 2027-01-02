package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestHeapRetypeDep checks that a node does not get a marked type of another package
// (issue #1167). That type is not marked for this package, so the result is plain memory.
func TestHeapRetypeDep(t *testing.T) {
	dir := writeFiles(t, map[string]string{
		"go.mod":   "module m\n\ngo 1.24\n",
		"dep/d.go": "package dep\n\n//lean:heap\ntype D struct{ N int }\n",
		"p/p.go": `package p

import (
	"reflect"

	"m/dep"
)

//lean:heap
type P struct{ N int }

//lean:trusted
//lean:ensures true
func T(p *P) *dep.D { return reflect.ValueOf(p).Convert(reflect.TypeOf((*dep.D)(nil))).Interface().(*dep.D) }
`,
	})
	_, err := Dir(filepath.Join(dir, "p"), Options{})
	if err == nil || !strings.Contains(err.Error(), "T gives a //lean:heap node to") {
		t.Errorf("error = %v", err)
	}
}

// TestHeapRetype has bodies of trusted functions that get a node of the type P, and tells if
// each can give the node the marked type P3 (issue #1167).
func TestHeapRetype(t *testing.T) {
	for _, tc := range []struct {
		body string
		bad  bool
	}{
		{"return (*P3)(reflect.ValueOf(p).UnsafePointer())", true},
		{"return (*P3)(unsafe.Pointer(reflect.ValueOf(p).Pointer()))", true},
		{"f := reflect.Value.UnsafePointer; return (*P3)(f(reflect.ValueOf(p)))", true},
		{"var r *P3; from := (*unsafe.Pointer)(reflect.ValueOf(&p).UnsafePointer()); to := (*unsafe.Pointer)(reflect.ValueOf(&r).UnsafePointer()); *to = *from; return r", true},
		{"var v any = p; return (*P3)((*[2]unsafe.Pointer)(unsafe.Pointer(&v))[1])", true},
		{"var r *P3; copy(unsafe.Slice((*byte)(unsafe.Pointer(&r)), 8), unsafe.Slice((*byte)(unsafe.Pointer(&p)), 8)); return r", true},
		{"return *(**P3)(unsafe.Pointer(&p))", true},

		{"return &P3{N: p.N}", false},
		{"if reflect.DeepEqual(p, &P{}) { return nil }; return &P3{}", false},
	} {
		src := `package p

import (
	"reflect"
	"unsafe"
)

var (
	_ reflect.Kind
	_ unsafe.Pointer
)

//lean:heap
type P struct{ N int }

//lean:heap
type P3 struct{ N int }

//lean:trusted
//lean:requires p != nil
//lean:ensures true
func T(p *P) *P3 { ` + tc.body + ` }
`
		_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
		if tc.bad && (err == nil || !strings.Contains(err.Error(), "converts a pointer to a //lean:heap node")) || !tc.bad && err != nil {
			t.Errorf("%s\n\terror = %v, want an error: %v", tc.body, err, tc.bad)
		}
	}
}
