package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestHeapGenericPackage has a package that calls a function of another one, which uses an
// instance of a generic //lean:heap type (#1566). The view of its state has the store of the
// instance: without it, the call would lose the nodes. A call of a generic function is an error.
func TestHeapGenericPackage(t *testing.T) {
	const gens = `package g

//lean:heap
type node[T any] struct {
	value T
	next  *node[T]
}

type List[T any] struct{ head *node[T] }

func (l *List[T]) Push(v T) { l.head = &node[T]{value: v, next: l.head} }

func First[T any](l *List[T]) T { return l.head.value }

func One(n int) int { l := &List[int]{}; l.Push(n); return First(l) }
`
	for _, c := range []struct{ name, code, lean, want string }{
		{"instance", "func F(n int) int { return g.One(n) }", "heapnode_1' := h.imported1", ""},
		{"method", "func F(l *g.List[int]) { l.Push(1) }", "", "a cross-package heap call of a generic function or method"},
		{"function", "func F(l *g.List[int]) int { return g.First(l) }", "", "a cross-package heap call of a generic function or method"},
	} {
		t.Run(c.name, func(t *testing.T) {
			dir := writeFiles(t, map[string]string{
				"go.mod": "module m\n\ngo 1.24\n",
				"g/g.go": gens,
				"p/p.go": "package p\n\nimport \"m/g\"\n\n" + c.code + "\n",
			})
			res, err := Dir(filepath.Join(dir, "p"), Options{})
			switch {
			case c.want != "" && (err == nil || !strings.Contains(err.Error(), c.want)):
				t.Errorf("no error with %q: %v", c.want, err)
			case c.want == "" && err != nil:
				t.Errorf("unexpected error: %v", err)
			case c.want == "" && !strings.Contains(res.Gen, c.lean):
				t.Errorf("no %q in\n%s", c.lean, res.Gen)
			}
		})
	}
}
