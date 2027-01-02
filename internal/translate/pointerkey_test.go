package translate

import (
	"strings"
	"testing"
)

// Two allocations holding the same value must still be two keys (#336).
// Go returns 230 here. The value model used to return 140.
func TestPointerMapKeys(t *testing.T) {
	for name, src := range map[string]string{
		"literal": `func F() int {
			p, q := new(int), new(int)
			*p = 1
			*q = 1
			m := map[*int]int{p:10, q:20}
			return len(m)*100 + m[p] + m[q]
		}`,
		"parameter": "func F(m map[*int]int, p *int) int { return m[p] }",
		"nested":    "type K struct { A [2]*int }; func F(k K) int { m := make(map[K]int); m[k] = 1; return len(m) }",
		"named":     "type M map[*int]int; func F(m M) int { return len(m) }",
	} {
		t.Run(name, func(t *testing.T) {
			_, err := Sources(map[string][]byte{"input.go": []byte("package p\n" + src)}, Options{})
			if err == nil || !strings.Contains(err.Error(), "pointer identity") {
				t.Fatalf("want a pointer identity error, got %v", err)
			}
		})
	}
}

// The key of a map can be a type parameter: the call of the generic function is
// refused if its type argument compares addresses in Go.
func TestGenericMapKeys(t *testing.T) {
	const f = "package p\nfunc F[K comparable](k K) int { return map[K]int{k: 1}[k] }\n"
	for name, tc := range map[string]struct{ src, err string }{
		"declaration": {"", ""},
		"string":      {"func G(s string) int { return F(s) }", ""},
		"pointer":     {"func G(p *int) int { return F(p) }", "the type argument *int of the comparable type parameter K"},
		"struct":      {"type S struct{ P *int }\nfunc G(s S) int { return F(s) }", "the type argument S of the comparable type parameter K"},
		"interface":   {"func G(x any) int { return F(x) }", "the type argument any of the comparable type parameter K"},
		"deferred":    {"func G(p *int) { defer F(p) }", "the type argument *int of the comparable type parameter K"},
	} {
		t.Run(name, func(t *testing.T) {
			_, err := Sources(map[string][]byte{"input.go": []byte(f + tc.src)}, Options{})
			if tc.err == "" && err != nil || tc.err != "" && (err == nil || !strings.Contains(err.Error(), tc.err)) {
				t.Fatalf("want %q, got %v", tc.err, err)
			}
		})
	}
}

func TestHeapMapKeys(t *testing.T) {
	const src = `package p
//lean:heap
type Node struct { N int }
func F(m map[*Node]int, p *Node) int { return m[p] }
`
	if _, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{}); err != nil {
		t.Fatal(err)
	}
}
