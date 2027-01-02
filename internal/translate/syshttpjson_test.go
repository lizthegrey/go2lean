package translate

import (
	"strings"
	"testing"
)

// json.Marshal in a handler runs no code of the program, but for one form of
// MarshalJSON, and reads no memory that the model does not have.
func TestHTTPMarshalShapes(t *testing.T) {
	const src = `package handlers
import ("encoding/json"; "fmt"; "net/http"; "sync"; "sync/atomic")
type node struct {
	Name string
	F FIELD
	gen int
	mu, other sync.RWMutex
	hits atomic.Int64
}
METHOD
func sink(b []byte) {}
type in struct { X int }
//lean:system
func Run() {
	a := &node{Name: "a"}
	c := node{}
	nodes := map[string]*node{"a": a}
	var mu sync.Mutex
	PROGRAM
	m := http.NewServeMux()
	m.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
		n := nodes["a"]
		HANDLER
	})
	s := &http.Server{Handler: m}
	_ = s.ListenAndServe()
	mu.Lock()
	mu.Unlock()
	a.hits.Add(1)
	c.gen = len(nodes)
	fmt.Println("end")
}`
	const (
		form    = `func (n *node) MarshalJSON() ([]byte, error) { type alias node; n.mu.RLock(); defer n.mu.RUnlock(); return json.Marshal((*alias)(n)) }`
		locks   = `type inner struct { X int; mu sync.RWMutex }; func (n *inner) MarshalJSON() ([]byte, error) { type alias inner; n.mu.RLock(); defer n.mu.RUnlock(); return json.Marshal((*alias)(n)) }`
		handler = `b, err := json.Marshal(n); if err != nil { return }; fmt.Fprintf(w, "%s", b)`
	)
	build := func(field, method, program, handler string) error {
		text := strings.NewReplacer("FIELD", field, "METHOD", method, "PROGRAM", program, "HANDLER", handler).Replace(src)
		_, err := Sources(map[string][]byte{"handler.go": []byte(text)}, Options{})
		return err
	}
	for _, method := range []string{"", form, strings.NewReplacer("RLock", "Lock", "RUnlock", "Unlock").Replace(form),
		`func (n *node) String() string { return "x" }`} {
		if err := build("in", method, "", handler); err != nil {
			t.Fatalf("%s: %v", method, err)
		}
	}
	// A lock of the node or of the nodes in its map, and not both.
	for field, method := range map[string]string{"map[string]*inner": locks, "struct{ A, B map[string]*inner }": locks, "map[string]*plain": form + "\ntype plain struct { X int }"} {
		if err := build(field, method, "", handler); err != nil {
			t.Fatalf("%s: %v", field, err)
		}
	}
	change := func(old, new string) string {
		if !strings.Contains(form, old) {
			t.Fatalf("the form has no %s", old)
		}
		return strings.Replace(form, old, new, 1)
	}
	for _, tc := range []struct{ name, field, method, program, handler string }{
		{name: "method of the value", method: strings.Replace(change("*node) M", "node) M"), "(n))", "(&n))", 1)},
		{name: "method with no lock", method: change("n.mu.RLock(); defer n.mu.RUnlock(); ", "")},
		{name: "method with no unlock", method: change("defer n.mu.RUnlock(); ", "")},
		{name: "method that unlocks first", method: change("defer ", "")},
		{name: "method that unlocks another lock", method: change("n.mu.RUnlock", "n.other.RUnlock")},
		{name: "method with the lock of another node", method: change("n.mu.RLock(); defer n.mu", "last.mu.RLock(); defer last.mu") + "\nvar last = &node{}"},
		{name: "method with a wrong unlock", method: change("RUnlock", "Unlock")},
		{name: "method with TryRLock", method: change("RLock()", "TryRLock()")},
		{name: "method with an effect", method: change("type alias node; ", "type alias node; n.gen++; ")},
		{name: "method with an effect later", method: change("return", "n.gen++; return")},
		{name: "method that calls itself", method: change("alias node", "alias = node")},
		{name: "method with the type itself", method: change("(*alias)(n)", "(*node)(n)")},
		{name: "method of another value", method: change("(*alias)(n)", "(*alias)(last)") + "\nvar last = &node{}"},
		{name: "method with a copy", method: change("(*alias)(n)", "alias(*n)")},
		{name: "method with another type", method: change("(*alias)(n)", "&in{n.gen}")},
		{name: "trusted method", method: "//lean:trusted\n" + form},
		{name: "MarshalText", method: `func (n *node) MarshalText() ([]byte, error) { n.gen++; return nil, nil }`},
		{name: "two methods", method: form + "\n" + `func (n *node) MarshalText() ([]byte, error) { n.gen++; return nil, nil }`},
		{name: "method of the second version", method: `func (n *node) MarshalJSONTo(x int) error { n.gen++; return nil }`},
		{name: "AppendText", method: `func (n *node) AppendText(b []byte) ([]byte, error) { n.gen++; return b, nil }`},
		{name: "method of a field", method: form + "\n" + `func (x in) MarshalJSON() ([]byte, error) { hits++; return nil, nil }; var hits int`},
		{name: "method of a pointer to a field", method: `func (x *in) MarshalJSON() ([]byte, error) { x.X++; return nil, nil }`},
		{name: "error in a field", field: "fault", method: `type fault struct { N int; E error }; func (x fault) MarshalJSON() ([]byte, error) { return nil, x.E }`},
		{name: "errors in a field", field: "faults", method: `type faults []error; func (x faults) MarshalJSON() ([]byte, error) { for _, e := range x { return nil, e }; return nil, nil }`},
		{name: "text method of a field", method: `func (x in) MarshalText() ([]byte, error) { hits++; return nil, nil }; var hits int`},
		{name: "IsZero of a field", field: "in `json:\",omitzero\"`", method: `func (x *in) IsZero() bool { x.X++; return false }`},
		{name: "method of an element", field: "[]in", method: `func (x in) MarshalText() ([]byte, error) { hits++; return nil, nil }; var hits int`},
		{name: "method of a key", field: "map[key]int", method: `type key string; func (x key) MarshalText() ([]byte, error) { hits++; return nil, nil }; var hits int`},
		{name: "interface", field: "any"},
		{name: "pointer in an element", field: "[]struct{ P *in }"},
		{name: "pointer to a number", field: "*int"},
		{name: "function", field: "func()"},
		{name: "channel", field: "chan int"},
		{name: "error", field: "error"},
		{name: "number with a fraction", field: "float64"},
		{name: "type of the library", field: "json.RawMessage"},
		{name: "map of the same nodes", field: "map[string]*node"},
		{name: "lock in a lock", field: "map[string]*inner", method: form + "\n" + locks},
		{name: "lock in a lock, in a field", field: "struct{ M map[string]*inner }", method: form + "\n" + locks},
		{name: "lock in a lock, through a node with none", field: "map[string]*mid", method: form + "\ntype mid struct { X int; M map[string]*inner }\n" + locks},
		{name: "slice of maps of nodes", field: "[]map[string]*inner", method: `type inner struct { X int }`},
		{name: "embedded field", field: "in; in"},
		{name: "embedded field with a name", field: "in; inner", method: `type inner struct { X int }`},
		{name: "embedded field of a field", field: "outer", method: `type outer struct { in }`},
		{name: "marshal with a lock", handler: `mu.Lock(); b, err := json.Marshal(n); mu.Unlock(); if err != nil { return }; fmt.Fprintf(w, "%s", b)`},
		{name: "MarshalIndent", handler: strings.Replace(handler, "json.Marshal(n)", `json.MarshalIndent(n, "", "")`, 1)},
		{name: "field of a node", handler: strings.Replace(handler, "json.Marshal(n)", `json.Marshal(n.F)`, 1)},
		{name: "node of an expression", handler: strings.Replace(handler, "json.Marshal(n)", `json.Marshal(nodes["a"])`, 1) + `; g := n.gen; fmt.Fprintf(w, "%d", g)`},
		{name: "struct with a lock", handler: strings.Replace(handler, "json.Marshal(n)", `json.Marshal(c)`, 1) + `; g := n.gen; fmt.Fprintf(w, "%d", g)`},
		{name: "write to the bytes", handler: strings.Replace(handler, "fmt", "b[0] = 1; fmt", 1)},
		{name: "bytes to a function", handler: strings.Replace(handler, "fmt", "sink(b); fmt", 1)},
		{name: "bytes to a goroutine", handler: strings.Replace(handler, "fmt", "go sink(b); fmt", 1)},
		{name: "another name of the bytes", handler: strings.Replace(handler, "fmt", "x := b; x[0] = 1; fmt", 1)},
		{name: "bytes as a message", handler: strings.Replace(handler, "fmt", "http.Error(w, string(b), 500); fmt", 1)},
		{name: "new value for the bytes", handler: strings.Replace(handler, "fmt", "b, err = json.Marshal(n); fmt", 1)},
		{name: "marshal in the program", program: `_, _ = json.Marshal(a)`},
		{name: "call of the method in the program", method: form, program: `_, _ = a.MarshalJSON()`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			if tc.field == "" {
				tc.field = "in"
			}
			if tc.handler == "" {
				tc.handler = handler
			}
			err := build(tc.field, tc.method, tc.program, tc.handler)
			if err == nil || !strings.Contains(err.Error(), "unsupported") {
				t.Errorf("error: %v", err)
			}
		})
	}
}
