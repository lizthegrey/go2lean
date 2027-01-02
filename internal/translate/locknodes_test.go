package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestLockNodes has functions that lock a struct, or acquire an atomic in it, and use a node. If the
// struct can reach a node, the nodes are unknown after that, and the contract does not say that they
// stay the same (issue #1922).
func TestLockNodes(t *testing.T) {
	t.Parallel()
	const head = "//lean:heap\ntype N struct {\n\tV    int\n\tNext *N\n}\n\ntype C struct {\n\tmu sync.Mutex\n\trw sync.RWMutex\n\tr  atomic.Int64\n\tn  *N\n}\n\ntype Q struct {\n\tmu sync.Mutex\n\tk  int\n}\n\n"
	const trusted = "//lean:trusted\n//lean:requires c != nil\n//lean:ensures true\n"
	const f = "//lean:requires c != nil\n//lean:may_panic\n//lean:ensures result\nfunc F(c *C) bool {\n\t"
	const two = "n := c.n; a := n.V; %u; %l; return a == n.V }"
	body := func(lock, unlock string) string {
		return f + lock + "; " + strings.NewReplacer("%u", unlock, "%l", lock).Replace(two)
	}
	const lib = "package lib\n\nimport \"sync\"\n\ntype Box[T any] struct {\n\tmu sync.Mutex\n\tv  T\n}\n\n//lean:requires b != nil\nfunc (b *Box[T]) Take() T { b.mu.Lock(); defer b.mu.Unlock(); return b.v }\n\n//lean:requires b != nil\nfunc (b *Box[T]) Len() int { return 1 }\n\ntype Count struct {\n\tmu sync.Mutex\n\tk  int\n}\n\n//lean:requires c != nil\nfunc (c *Count) Inc() { c.mu.Lock(); c.k++; c.mu.Unlock() }\n"
	for name, tc := range map[string]struct {
		code string
		// keeps: the contract of F says that the nodes stay the same.
		keeps bool
		// bad is a part of the error, if there is one.
		bad string
	}{
		"a lock":                        {body("c.mu.Lock()", "c.mu.Unlock()"), false, ""},
		"a read lock":                   {body("c.rw.RLock()", "c.rw.RUnlock()"), false, ""},
		"an atomic":                     {f + "n := c.n; a := n.V; c.r.Store(1); x := c.r.Load(); return x != 2 || a == n.V }", false, ""},
		"a method":                      {"func (c *C) lock() { c.mu.Lock() }\n\n" + body("c.lock()", "c.mu.Unlock()"), false, ""},
		"a trusted lock":                {trusted + "func lock(c *C) { c.mu.Lock() }\n\n" + body("lock(c)", "c.mu.Unlock()"), false, ""},
		"a trusted call":                {"func l(c *C) { c.mu.Lock() }\n\n" + trusted + "func lock(c *C) { l(c) }\n\n" + body("lock(c)", "c.mu.Unlock()"), false, ""},
		"a trusted literal":             {trusted + "func lock(c *C) { func() { c.mu.Lock() }() }\n\n" + body("lock(c)", "c.mu.Unlock()"), false, ""},
		"a trusted atomic":              {trusted + "func wait(c *C) { for c.r.Load() != 2 { } }\n\n" + f + "n := c.n; a := n.V; c.r.Store(1); wait(c); return a == n.V }", false, ""},
		"a struct in a struct":          {"type O struct{ in *C }\n\n//lean:requires o != nil && o.in != nil\n//lean:may_panic\n//lean:ensures result\nfunc F(o *O) bool { o.in.mu.Lock(); n := o.in.n; a := n.V; o.in.mu.Unlock(); o.in.mu.Lock(); return a == n.V }", false, ""},
		"an element":                    {"//lean:requires len(cs) > 0\n//lean:may_panic\n//lean:ensures result\nfunc F(cs []C) bool { cs[0].mu.Lock(); n := cs[0].n; a := n.V; cs[0].mu.Unlock(); cs[0].mu.Lock(); return a == n.V }", false, ""},
		"a map of nodes":                {"type D struct {\n\tmu sync.Mutex\n\tm  map[int]*N\n}\n\n//lean:requires d != nil\n//lean:may_panic\n//lean:ensures result\nfunc F(d *D) bool { d.mu.Lock(); n := d.m[1]; a := n.V; d.mu.Unlock(); d.mu.Lock(); return a == n.V }", false, ""},
		"a generic box":                 {"type Box[T any] struct {\n\tmu sync.Mutex\n\tv  T\n}\n\n//lean:requires b != nil\nfunc (b *Box[T]) Take() T { b.mu.Lock(); defer b.mu.Unlock(); return b.v }\n\n//lean:requires b != nil\n//lean:may_panic\n//lean:ensures result\nfunc F(b *Box[*N]) bool { n := b.Take(); a := n.V; m := b.Take(); return m != n || a == m.V }", false, ""},
		"a box of another package":      {"//lean:requires b != nil\n//lean:may_panic\n//lean:ensures result\nfunc F(b *lib.Box[*N]) bool { n := b.Take(); a := n.V; m := b.Take(); return m != n || a == m.V }", false, ""},
		"a statement that reads a node": {f + "n := c.n; return n.V == int(c.r.Load()) }", false, "Go does not say which is first"},

		"a struct with no node":                  {"//lean:requires q != nil && n != nil\n//lean:ensures result\nfunc F(q *Q, n *N) bool { a := n.V; q.mu.Lock(); q.mu.Unlock(); return a == n.V }", true, ""},
		"an unlock":                              {f + "n := c.n; a := n.V; c.mu.Unlock(); return a == n.V }", true, ""},
		"a store":                                {f + "n := c.n; a := n.V; c.r.Store(1); return a == n.V }", true, ""},
		"a local lock":                           {f + "var mu sync.Mutex; n := c.n; a := n.V; mu.Lock(); mu.Unlock(); return a == n.V }", true, ""},
		"a trusted unlock":                       {trusted + "func unlock(c *C) { c.mu.Unlock() }\n\n" + f + "n := c.n; a := n.V; unlock(c); return a == n.V }", true, ""},
		"a lock in another package with no node": {"//lean:requires c != nil && n != nil\n//lean:ensures result\nfunc F(c *lib.Count, n *N) bool { a := n.V; c.Inc(); return a == n.V }", true, ""},
		"no lock in another package":             {"//lean:requires b != nil && n != nil\n//lean:ensures result\nfunc F(b *lib.Box[*N], n *N) bool { a := n.V; b.Len(); return a == n.V }", true, ""},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			src := "package p\n\n"
			for _, path := range []string{"m/lib", "sync", "sync/atomic"} {
				if strings.Contains(head+tc.code, path[strings.LastIndex(path, "/")+1:]+".") {
					src += "import \"" + path + "\"\n\n"
				}
			}
			dir := writeFiles(t, map[string]string{"go.mod": "module m\n\ngo 1.24\n", "lib/lib.go": lib, "p/p.go": src + head + tc.code + "\n"})
			res, err := Dir(filepath.Join(dir, "p"), Options{})
			if tc.bad != "" {
				if err == nil || !strings.Contains(err.Error(), tc.bad) {
					t.Errorf("error = %v, want %q", err, tc.bad)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			_, spec, ok := strings.Cut(res.Gen, "abbrev F.spec ")
			spec, _, _ = strings.Cut(spec, "\n\n")
			// The precondition has h = h0, and a frame has h.heapN = h0.heapN.
			if keeps := strings.Contains(spec, "= h0.heapN"); !ok || keeps != tc.keeps {
				t.Errorf("the contract keeps the nodes = %v, want %v:\n%s", keeps, tc.keeps, spec)
			}
		})
	}
}
