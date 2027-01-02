package translate

import (
	"strings"
	"testing"
)

func TestRuntimeCallers(t *testing.T) {
	const header = "package p\nimport rt \"runtime\"\n"
	for name, src := range map[string]string{
		"slice":   `func F(skip int, pcs []uintptr) int {n:=rt.Callers(skip,pcs); return n}`,
		"array":   `func F() uintptr {var pcs [32]uintptr; n:=rt.Callers(3,pcs[:]); if n==0{return 0};return pcs[0]}`,
		"discard": `func F() uintptr {pcs:=make([]uintptr,4); _ = rt.Callers(0,pcs); return pcs[0]}`,
		"nil":     `func F() int {n:=rt.Callers(1,nil);return n}`,
	} {
		t.Run(name, func(t *testing.T) {
			res, err := Sources(map[string][]byte{"p.go": []byte(header + src)}, Options{})
			if err != nil {
				t.Fatal(err)
			}
			want := map[string]string{"slice": "pcs_1 := r.2", "array": "pcs.splice 0 pcs.len r.2", "discard": "pcs := r.2", "nil": "default : (Slice UInt64)"}[name]
			if !strings.Contains(res.Gen, "Std.runtimeCallers") || !strings.Contains(res.Gen, "GoIO") || !strings.Contains(res.Gen, want) {
				t.Fatal(res.Gen)
			}
		})
	}
	for name, src := range map[string]string{
		"closure": `func F() {f:=func(){p:=make([]uintptr,3);rt.Callers(0,p)};f()}`,
		"alias":   `func F(p []uintptr) uintptr {q:=p;rt.Callers(0,p);return q[0]}`,
		"value":   `func F(p []uintptr) int {f:=rt.Callers;return f(0,p)}`,
	} {
		t.Run(name, func(t *testing.T) {
			r, err := Sources(map[string][]byte{"p.go": []byte(header + src)}, Options{})
			if err == nil {
				t.Fatal(r.Gen)
			}
			want := map[string]string{"closure": "in a function literal", "alias": "shares its memory", "value": "unsupported: this selector"}[name]
			if !strings.Contains(err.Error(), want) {
				t.Fatalf("want %s, got %v", want, err)
			}
		})
	}
}
