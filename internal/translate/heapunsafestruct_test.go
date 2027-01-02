package translate

import (
	"regexp"
	"testing"
)

// TestHeapUnsafeStruct has bodies of trusted functions that write the plain memory z as a
// node that is in a larger type (issue #1168): the caller must take back z.
func TestHeapUnsafeStruct(t *testing.T) {
	back := regexp.MustCompile(`opaque T .*\(Option Z\) :=`)
	for _, body := range []string{
		"x := (*X)(unsafe.Pointer(z)); p := &x.p; p.N = 40",
		"x := (*X)(unsafe.Pointer(z)); x.p.N = 40",
		"x := (*X)(unsafe.Pointer(z)); x.p.set()",
		"x := (*[1]X)(unsafe.Pointer(z)); p := &x[0].p; p.N = 40",
		"x := (*[1]P)(unsafe.Pointer(z)); p := &x[0]; p.N = 40",
		"x := unsafe.Slice((*X)(unsafe.Pointer(z)), 1); p := &x[0].p; p.N = 40",
		"x := reflect.ValueOf(z).Convert(reflect.TypeOf((*X)(nil))).Interface().(*X); p := &x.p; p.N = 40",
	} {
		src := `package p

import (
	"reflect"
	"unsafe"
)

var _ reflect.Kind

//lean:heap
type P struct{ N int }

func (p *P) set() { p.N = 40 }

type Z struct{ N int }

//lean:trusted
//lean:requires z != nil
//lean:ensures true
func T(z *Z) {
	type X struct{ p P }
	` + body + `
}

//lean:may_panic
//lean:requires z != nil
//lean:ensures true
func F(z *Z) int { T(z); return z.N }

var _ unsafe.Pointer
`
		r, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
		if err != nil {
			t.Errorf("%s\n\terror = %v", body, err)
		} else if !back.MatchString(r.Gen) {
			t.Errorf("%s\n\tthe model does not give z back", body)
		}
	}
}
