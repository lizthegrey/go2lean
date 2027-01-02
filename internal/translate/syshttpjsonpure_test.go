package translate

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const pureSource = `package handlers
import ("encoding/json"; "errors"; "fmt"; "net/http"; "strings"; "sync")
var errTwo = errors.New("x")
type port struct { Host, Container uint16 }
func (p port) String() string { if p.Host == p.Container { return fmt.Sprint(p.Host) }; return fmt.Sprintf("%d:%d", p.Container, p.Host) }
func (p port) loop() string { return p.loop() }
type ports []port
METHOD
type words []string
type named string
func (n named) String() string { count++; return "x" }
type task struct { Sh string; Ports ports; Probe *port; Next *task }
type node struct {
	Name string
	Task task
	mu sync.RWMutex
}
type bad int
func (bad) Error() string { count++; return "bad" }
type worse struct { n int }
func (*worse) Error() string { count++; return "worse" }
var errOne error = bad(1)
func fail() error { return bad(1) }
func fails() ([]byte, error) { return nil, bad(1) }
var count int
var table = []string{"a"}
func bump() string { count++; return "x" }
func join(xs ...string) string { return strings.Join(xs, ",") }
func (n *node) MarshalJSON() ([]byte, error) { type alias node; n.mu.RLock(); defer n.mu.RUnlock(); return json.Marshal((*alias)(n)) }
//lean:system
func Run() {
	a := &node{Name: "a"}
	nodes := map[string]*node{"a": a}
	PROGRAM
	m := http.NewServeMux()
	m.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
		n := nodes["a"]
		b, err := json.Marshal(n)
		if err != nil { return }
		fmt.Fprintf(w, "%s", b)
	})
	s := &http.Server{Handler: m}
	_ = s.ListenAndServe()
}`

// A MarshalJSON of a field gets a copy, whose slices are those of the field. It
// can only compute with it.
func TestHTTPMarshalFieldMethods(t *testing.T) {
	for _, tc := range []struct {
		name, body string
		ok         bool
	}{
		{"Kit", `var x words; for _, port := range p { x = append(x, port.String()) }; return json.Marshal(x)`, true},
		{"constant", `return []byte("null"), nil`, true},
		{"numbers", `n := 0; for i := range p { n += int(p[i].Host); if n > 10 { break } }; return json.Marshal(n)`, true},
		{"function", `x := join(p[0].String(), "x"); return json.Marshal(strings.ToUpper(x))`, true},
		{"error", `if len(p) == 0 { return nil, fmt.Errorf("no ports: %d", len(p)) }; return json.Marshal(map[string]int{"n": len(p)})`, true},

		{"write to an element", `p[0].Host = 1; return json.Marshal(1)`, false},
		{"new element", `p[0] = port{}; return json.Marshal(1)`, false},
		{"append to the field", `p = append(p, port{}); return json.Marshal(1)`, false},
		{"append to a part of the field", `x := p[:0]; x = append(x, port{}); return json.Marshal(1)`, false},
		{"append to another name", `var x ports; x = p[:1]; x = append(x, port{}); return json.Marshal(1)`, false},
		{"append to the variable of a range", `var x ports; for _, x = range []ports{p[:0]} { x = append(x, port{}) }; return json.Marshal(1)`, false},
		{"append to a result of an append", `var x ports; y := append(p[:0], x...); return json.Marshal(len(y))`, false},
		{"append to the field with another name", `var x ports; x = p; x = append(x, port{}); return json.Marshal(len(x))`, false},
		{"append to the field from a range", `var x ports; for _, x = range []ports{p} { x = append(x, port{}) }; return json.Marshal(len(x))`, false},
		{"copy with a result", `n := copy(p, ports{{1, 2}}); return json.Marshal(n)`, false},
		{"print with a result", `n, _ := fmt.Println("x"); return json.Marshal(n)`, false},
		{"address", `q := &p[0]; return json.Marshal(q == nil)`, false},
		{"error of the program", `return nil, bad(1)`, false},
		{"error of the program in a variable", `var e error = bad(1); return nil, e`, false},
		{"error of the program in an assignment", `var e error; e = bad(1); return nil, e`, false},
		{"error of the program from a function", `return nil, fail()`, false},
		{"error of the program from two results", `b, err := fails(); return b, err`, false},
		{"error of the program with a pointer", `return nil, &worse{}`, false},
		{"error of the program in a slice", `for _, e := range []error{bad(1)} { return nil, e }; return json.Marshal(1)`, false},
		{"error of the program in a struct", `x := struct{ E error }{bad(1)}; return nil, x.E`, false},
		{"error of the program that wraps", `return nil, fmt.Errorf("x: %w", bad(1))`, false},
		{"error in an any", `var x any = bad(1); e, _ := x.(error); return nil, e`, false},
		{"error of the package", `return nil, errOne`, false},
		{"error of the library", `b, err := json.Marshal(len(p)); if err != nil { return nil, err }; return b, errors.New("x")`, true},
		{"variable of the package", `count++; return json.Marshal(1)`, false},
		{"read of a variable of the package", `return json.Marshal(table)`, false},
		{"read of a number of the package", `return json.Marshal(count)`, false},
		{"function with an effect", `return json.Marshal(bump())`, false},
		{"method of a type for fmt", `return json.Marshal(fmt.Sprint(named("x")))`, false},
		{"any for fmt", `var x any = named("x"); return json.Marshal(fmt.Sprint(x))`, false},
		{"field for fmt", `return json.Marshal(fmt.Sprint(p))`, false},
		{"Marshal of the field", `return json.Marshal(p)`, false},
		{"Marshal of an any", `var x any = p; return json.Marshal(x)`, false},
		{"Marshal of a pointer", `return json.Marshal(&p[0])`, false},
		{"copy", `copy(p, p[1:]); return json.Marshal(1)`, false},
		{"clear", `clear(p); return json.Marshal(1)`, false},
		{"loop", `for { }`, false},
		{"loop with a condition", `for len(p) >= 0 { }; return json.Marshal(1)`, false},
		{"range over a number", `n := 1 << 62; for range n { }; return json.Marshal(1)`, false},
		{"goroutine", `go bump(); return json.Marshal(1)`, false},
		{"defer", `defer bump(); return json.Marshal(1)`, false},
		{"function literal", `f := func() { count++ }; f(); return json.Marshal(1)`, false},
		{"function value", `f := bump; return json.Marshal(f())`, false},
		{"method value", `f := p[0].loop; return json.Marshal(f())`, false},
		{"recursion", `return json.Marshal(p[0].loop())`, false},
		{"channel", `c := make(chan int); <-c; return json.Marshal(1)`, false},
		{"lock", `var mu sync.Mutex; mu.Lock(); mu.Lock(); return json.Marshal(1)`, false},
		{"print", `fmt.Println("x"); return json.Marshal(1)`, false},
		{"library", `http.DefaultServeMux = nil; return json.Marshal(1)`, false},
		{"jump", `again: goto again`, false},
		{"label", `out: for _, x := range p { if x.Host == 1 { continue out } }; return json.Marshal(1)`, true},
		{"select", `select {}`, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			src := strings.NewReplacer("METHOD", `func (p ports) MarshalJSON() ([]byte, error) { `+tc.body+` }`, "PROGRAM", "").Replace(pureSource)
			_, err := Sources(map[string][]byte{"handler.go": []byte(src)}, Options{})
			if tc.ok && err != nil || !tc.ok && (err == nil || !strings.Contains(err.Error(), "json.Marshal")) {
				t.Errorf("error: %v", err)
			}
		})
	}
}

// encoding/json ignores a method MarshalJSON with another signature.
func TestHTTPMarshalSignatures(t *testing.T) {
	const field = `func (p ports) MarshalJSON() ([]byte, error) { return nil, nil }`
	const node = `func (n *node) MarshalJSON() ([]byte, error) {`
	for _, tc := range []struct{ name, method, node string }{
		{"field: no error", `func (p ports) MarshalJSON() []byte { return nil }`, node},
		{"field: number", `func (p ports) MarshalJSON() int { return 1 }`, node},
		{"field: parameter", `func (p ports) MarshalJSON(x int) ([]byte, error) { return nil, nil }`, node},
		{"field: parameters", `func (p ports) MarshalJSON(x ...int) ([]byte, error) { return nil, nil }`, node},
		{"field: string", `func (p ports) MarshalJSON() (string, error) { return "", nil }`, node},
		{"field: other bytes", `type raw []byte; func (p ports) MarshalJSON() (raw, error) { return nil, nil }`, node},
		{"field: other error", `type fault interface { error }; func (p ports) MarshalJSON() ([]byte, fault) { return nil, nil }`, node},
		{"field: any", `func (p ports) MarshalJSON() ([]byte, any) { return nil, nil }`, node},
		{"node: any", field, `func (n *node) MarshalJSON() (any, error) {`},
		{"node: any for the error", field, `func (n *node) MarshalJSON() ([]byte, any) {`},
		{"node: parameter", field, `func (n *node) MarshalJSON(x ...int) ([]byte, error) {`},
		{"node: other bytes", `type raw []byte; ` + field, `func (n *node) MarshalJSON() (raw, error) {`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			if !strings.Contains(pureSource, node) {
				t.Fatal("no method of the node")
			}
			src := strings.NewReplacer("METHOD", tc.method, "PROGRAM", "", node, tc.node).Replace(pureSource)
			_, err := Sources(map[string][]byte{"handler.go": []byte(src)}, Options{})
			if err == nil || !strings.Contains(err.Error(), "json.Marshal") {
				t.Errorf("error: %v", err)
			}
		})
	}
}

// json.Marshal reads nothing through a pointer in a field, since the model has
// no such value: each statement that gives the field one is an error.
func TestHTTPMarshalNilPointers(t *testing.T) {
	for _, program := range []string{
		"",
		`a.Task.Probe = &port{}`,
		`a.Task.Probe = nil`,
		`q := &port{}; a.Task.Probe = q; q.Host = 1`,
		`q := &a.Task.Probe; *q = &port{}`,
		`a.Task = task{Probe: &port{}}`,
		`t := task{Probe: &port{}}; a.Task = t`,
		`var t task; t.Probe = &port{}; a.Task = t`,
		`b := &node{Task: task{Probe: &port{}}}; nodes["b"] = b`,
		`b := &node{Task: task{"", nil, &port{}, nil}}; nodes["b"] = b`,
		`t := task{}; b := &node{Task: t}; nodes["b"] = b`,
		`nodes["b"] = &node{Task: task{Probe: &port{}}}`,
		`for a.Task.Probe = range map[*port]int{} { }`,
		`a.Task.Probe, a.Name = &port{}, "x"`,
		`c := make(chan *port, 1); c <- &port{}; a.Task.Probe = <-c`,
		`_ = json.Unmarshal(nil, a)`,
		`a.Task.Probe.Host = 1`,
		`a.Task.Next = &a.Task`,
	} {
		t.Run(program, func(t *testing.T) {
			t.Parallel()
			src := strings.NewReplacer("METHOD", "", "PROGRAM", program).Replace(pureSource)
			_, err := Sources(map[string][]byte{"handler.go": []byte(src)}, Options{})
			if (program == "") != (err == nil) || err != nil && !strings.Contains(err.Error(), "unsupported") {
				t.Errorf("error: %v", err)
			}
		})
	}
}

// The types can be in another package of the program, as in Kit.
func TestHTTPMarshalOtherPackage(t *testing.T) {
	const main = `package main
import ("encoding/json"; "fmt"; "net/http"; "example.com/p/types")
type node struct { Name string; Task types.Task }
//lean:system
func main() {
	a := &node{Name: "a"}
	nodes := map[string]*node{"a": a}
	m := http.NewServeMux()
	m.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
		n := nodes["a"]
		b, err := json.Marshal(n)
		if err != nil { return }
		fmt.Fprintf(w, "%s", b)
	})
	s := &http.Server{Handler: m}
	_ = s.ListenAndServe()
}
`
	const kit = `package types
import ("encoding/json"; "fmt")
type Port struct { ContainerPort, HostPort uint16 }
func (p Port) GetHostPort() uint16 { if p.HostPort == 0 { return p.ContainerPort }; return p.HostPort }
func (p Port) String() string { if p.GetHostPort() == p.ContainerPort { return fmt.Sprint(p.ContainerPort) }; return fmt.Sprintf("%d:%d", p.ContainerPort, p.GetHostPort()) }
func (p Port) MarshalJSON() ([]byte, error) { return json.Marshal(p.String()) }
type Strings []string
func (p Strings) String() string { return "x" }
type Ports []Port
func (p Ports) MarshalJSON() ([]byte, error) { var x Strings; for _, port := range p { x = append(x, port.String()) }; return json.Marshal(x) }
type Probe struct { Path string }
func (p Probe) MarshalJSON() ([]byte, error) { return json.Marshal(p.Path) }
type Task struct { Sh string; Ports Ports; One Port; Env map[string]string; Probe *Probe }
var Count int
`
	for _, tc := range []struct {
		name, old, new string
		ok             bool
	}{
		{name: "Kit", ok: true},
		{name: "effect", old: "var x Strings;", new: "var x Strings; Count++;"},
		{name: "effect in a call", old: "if p.HostPort == 0 {", new: "if Count++; p.HostPort == 0 {"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			src := kit
			if tc.old != "" {
				if !strings.Contains(kit, tc.old) {
					t.Fatal("no change")
				}
				src = strings.Replace(kit, tc.old, tc.new, 1)
			}
			for name, text := range map[string]string{"go.mod": "module example.com/p\n\ngo 1.24\n", "main.go": main, "types/types.go": src} {
				if err := os.MkdirAll(filepath.Dir(filepath.Join(dir, name)), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o600); err != nil {
					t.Fatal(err)
				}
			}
			_, err := Dir(dir, Options{})
			if tc.ok != (err == nil) || err != nil && !strings.Contains(err.Error(), "json.Marshal") {
				t.Errorf("error: %v", err)
			}
		})
	}
}
