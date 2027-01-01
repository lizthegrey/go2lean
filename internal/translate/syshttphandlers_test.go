package translate

import (
	"fmt"
	"strings"
	"testing"
)

func TestHTTPHandlerBoundaries(t *testing.T) {
	cases := []struct{ name, body string }{
		{"use request", "http.Error(w, r.Method, 500)"},
		{"alias writer", "x := w; http.Error(x, \"no\", 500)"},
		{"other writer", "http.Error(other, \"no\", 500)"},
		{"lookalike", "other.Write([]byte(\"x\"))"},
		{"retain writer", "other = w"},
		{"retain header", "h := w.Header(); h.Set(\"X\", \"abc\")"},
		{"read header", "http.Error(w, w.Header().Get(\"X\"), 500)"},
		{"argument panic", "http.Error(w, []string{}[0], 500)"},
		{"message callback", "http.Error(w, message(), 500)"},
		{"write callback", "w.Write([]byte(message()))"},
		{"header callback", "w.Header().Set(\"X\", message())"},
		{"invalid status", "http.Error(w, \"no\", 1000)"},
		{"dynamic status", "http.Error(w, \"no\", status)"},
		{"capture", "counter++"},
		{"write count", "n, _ := w.Write([]byte(\"x\")); if n == 0 { return }"},
		{"write error identity", "_, e := w.Write([]byte(\"x\")); if e == http.ErrServerClosed { return }"},
		{"defer", "defer http.Error(w, \"no\", 500)"},
		{"goroutine", "go http.Error(w, \"no\", 500)"},
		{"panic", "panic(\"no\")"},
		{"nil error", "_, e := w.Write([]byte(\"x\")); if e == nil { http.Error(w, e.Error(), 500) }"},
		{"different error", "_, e := w.Write([]byte(\"x\")); _, f := w.Write([]byte(\"y\")); if e != nil { http.Error(w, f.Error(), 500) }"},
		{"overwrite error", "_, e := w.Write([]byte(\"x\")); if e != nil { _, e = w.Write([]byte(\"y\")); http.Error(w, e.Error(), 500) }"},
		{"hidden in branch", "_, e := w.Write([]byte(\"x\")); if e != nil { return } else { status++ }"},
		{"flusher in a variable", "f := w.(http.Flusher); f.Flush()"},
		{"flusher with ok", "if f, ok := w.(http.Flusher); ok { f.Flush() }"},
		{"flush another writer", "other.(http.Flusher).Flush()"},
		{"flush a shadowed writer", "{ w := other; w.(http.Flusher).Flush() }"},
		{"flush through a local type", "w.(Flusher).Flush()"},
		{"flush through a literal type", "w.(interface{ Flush() }).Flush()"},
		{"flush through a concrete type", "w.(*fake).Flush()"},
		{"flush with an error", "_ = w.(interface{ FlushError() error }).FlushError()"},
		{"assertion alone", "_ = w.(http.Flusher)"},
		{"flush method value", "f := w.(http.Flusher).Flush; f()"},
		{"defer flush", "defer w.(http.Flusher).Flush()"},
		{"flush in a goroutine", "go w.(http.Flusher).Flush()"},
		{"hijack", "w.(http.Hijacker).Hijack()"},
		{"reuse in a branch", "_, e := w.Write([]byte(\"x\")); if e != nil { if e != nil { _, e = w.Write([]byte(\"y\")) }; http.Error(w, e.Error(), 500) }"},
		{"reuse in an else", "_, e := w.Write([]byte(\"x\")); if e == nil { return } else { _, f := w.Write([]byte(\"y\")); if f == nil { return } else { _, e = w.Write([]byte(\"z\")) }; http.Error(w, e.Error(), 500) }"},
		{"reuse after the guard", "_, e := w.Write([]byte(\"x\")); if e != nil { return }; _, e = w.Write([]byte(\"y\")); http.Error(w, e.Error(), 500)"},
		{"stat into a captured error", "_, captured = os.Stat(\"x\")"},
		{"write into a captured error", "_, captured = w.Write([]byte(\"x\"))"},
		{"write into a global error", "_, global = w.Write([]byte(\"x\"))"},
		{"file info", "i, _ := os.Stat(\"x\"); if i == nil { return }"},
		{"stat of a computed path", "_, _ = os.Stat(message())"},
		{"stat of the path of the request", "_, _ = os.Stat(r.URL.Path)"},
		{"lookalike stat", "_, _ = fakeOS{}.Stat(\"x\")"},
		{"stat error identity", "_, e := os.Stat(\"x\"); if e == os.ErrNotExist { return }"},
		{"other file function", "_, _ = os.Create(\"x\")"},
		{"serve a computed path", "http.ServeFile(w, r, message())"},
		{"serve to another writer", "http.ServeFile(other, r, \"x\")"},
		{"serve another request", "http.ServeFile(w, request, \"x\")"},
		{"serve a changed request", "http.ServeFile(w, r.WithContext(nil), \"x\")"},
		{"serve a file system", "http.ServeFileFS(w, r, nil, \"x\")"},
		{"defer serve", "defer http.ServeFile(w, r, \"x\")"},
		{"loop ends a guard", "_, e := w.Write([]byte(\"x\")); if e != nil { for { http.Error(w, e.Error(), 500); _, e = w.Write([]byte(\"y\")) } }"},
		{"guard after a loop", "_, e := w.Write([]byte(\"x\")); if e != nil { for { _, e = w.Write([]byte(\"y\")); break }; http.Error(w, e.Error(), 500) }"},
		{"guard after a select", "_, e := w.Write([]byte(\"x\")); if e != nil { select { case <-r.Context().Done(): _, e = w.Write([]byte(\"y\")); default: }; http.Error(w, e.Error(), 500) }"},
		{"capture in a loop", "for { counter++ }"},
		{"capture in a select", "select { case <-r.Context().Done(): counter++; default: }"},
		{"loop with a condition", "for counter < 3 { }"},
		{"counting loop", "for i := 0; i < 3; i++ { }"},
		{"range loop", "for range 3 { }"},
		{"labeled break", "L: for { for { break L } }"},
		{"goto", "goto L; L: return"},
		{"receive from the program", "<-events"},
		{"select on the program", "select { case <-events: case <-r.Context().Done(): }"},
		{"send in a select", "select { case events <- 1: default: }"},
		{"empty select", "select {}"},
		{"wait for a captured context", "<-base.Done()"},
		{"wait with a value", "_, ok := <-r.Context().Done(); if ok { return }"},
		{"computed wait", "<-time.After(delay())"},
		{"lookalike wait", "<-fakeOS{}.After(1)"},
		{"wait for another request", "<-request.Context().Done()"},
		{"context in a variable", "c := r.Context(); <-c.Done()"},
		{"context error", "if r.Context().Err() != nil { return }"},
		{"context value", "if r.Context().Value(1) != nil { return }"},
		{"computed path name", "x := r.PathValue(message()); w.Write([]byte(x))"},
		{"changed path value", "x := r.PathValue(\"a\"); x = message(); w.Write([]byte(x))"},
		{"path value of another request", "x := request.PathValue(\"a\"); w.Write([]byte(x))"},
		{"path value with no variable", "_ = r.PathValue(\"a\"); w.Write([]byte(message()))"},
		{"path value as a path", "x := r.PathValue(\"a\"); http.ServeFile(w, r, x)"},
		{"stat of a path value", "x := r.PathValue(\"a\"); _, _ = os.Stat(x)"},
		{"set a path value", "r.SetPathValue(\"a\", \"b\")"},
		{"index of a path value", "x := r.PathValue(\"a\"); w.Write([]byte(x[1:]))"},
		{"open a computed path", "f, _ := os.Open(message()); f.Close()"},
		{"open a path value", "x := r.PathValue(\"a\"); f, _ := os.Open(x); f.Close()"},
		{"open to write", "f, _ := os.OpenFile(\"x\", os.O_RDWR, 0); f.Close()"},
		{"write a file", "f, _ := os.Open(\"x\"); f.Write([]byte(\"x\"))"},
		{"open into a captured file", "var e error; captured2, e = os.Open(\"x\"); _ = e"},
		{"file in another variable", "f, _ := os.Open(\"x\"); g := f; g.Close()"},
		{"file escapes", "f, _ := os.Open(\"x\"); file = f"},
		{"change a file", "f, _ := os.Open(\"x\"); f = file; f.Close()"},
		{"close another file", "file.Close()"},
		{"defer close of another file", "defer file.Close()"},
		{"defer code", "defer func() { counter++ }()"},
		{"go close", "f, _ := os.Open(\"x\"); go f.Close()"},
		{"seek with a call", "f, _ := os.Open(\"x\"); _, _ = f.Seek(int64(len(message())), 0)"},
		{"seek position", "f, _ := os.Open(\"x\"); n, _ := f.Seek(0, 0); if n == 0 { return }"},
		{"file name", "f, _ := os.Open(\"x\"); w.Write([]byte(f.Name()))"},
		{"scan standard input", "s := bufio.NewScanner(os.Stdin); for s.Scan() { }"},
		{"scan another file", "s := bufio.NewScanner(file); for s.Scan() { }"},
		{"scan a captured scanner", "for scan.Scan() { }"},
		{"text of a captured scanner", "x := scan.Text(); w.Write([]byte(x))"},
		{"error of a captured scanner", "e := scan.Err(); if e != nil { return }"},
		{"split function", "f, _ := os.Open(\"x\"); s := bufio.NewScanner(f); s.Split(split)"},
		{"scanner buffer", "f, _ := os.Open(\"x\"); s := bufio.NewScanner(f); s.Buffer(nil, 1)"},
		{"bytes of a scanner", "f, _ := os.Open(\"x\"); s := bufio.NewScanner(f); w.Write(s.Bytes())"},
		{"negated scan", "f, _ := os.Open(\"x\"); s := bufio.NewScanner(f); for !s.Scan() { }"},
		{"scan in an if", "f, _ := os.Open(\"x\"); s := bufio.NewScanner(f); if s.Scan() { return }"},
		{"scan error identity", "f, _ := os.Open(\"x\"); s := bufio.NewScanner(f); if s.Err() == bufio.ErrTooLong { return }"},
		{"init with an effect", "if counter++; counter > 0 { return }"},
		{"init of a captured error", "if _, captured = w.Write([]byte(\"x\")); captured != nil { return }"},
		{"init of a captured error with another test", "_, e := w.Write([]byte(\"x\")); if _, captured = w.Write([]byte(\"x\")); e != nil { return }"},
		{"seek another file", "_, _ = file.Seek(0, 0)"},
		{"init ends a guard", "_, e := w.Write([]byte(\"x\")); if e != nil { if _, e = w.Write([]byte(\"y\")); e == nil { }; http.Error(w, e.Error(), 500) }"},
		{"open ends a guard", "_, e := w.Write([]byte(\"x\")); if e != nil { f, e2 := os.Open(\"x\"); f.Close(); if e2 == nil { http.Error(w, e2.Error(), 500) } }"},
		{"scan loop ends a guard", "f, e := os.Open(\"x\"); s := bufio.NewScanner(f); if e != nil { for s.Scan() { http.Error(w, e.Error(), 500); _, e = w.Write([]byte(\"y\")) } }"},
		{"write of a captured field", "shared.n = 1"},
		{"write in a section", "mu.Lock(); shared.n = 1; mu.Unlock()"},
		{"increment in a section", "mu.Lock(); shared.n++; mu.Unlock()"},
		{"lock with no unlock", "mu.Lock(); x := shared.n; fmt.Fprintf(w, \"%d\", x)"},
		{"unlock alone", "mu.Unlock()"},
		{"wrong unlock", "shared.rw.RLock(); x := shared.n; shared.rw.Unlock(); fmt.Fprintf(w, \"%d\", x)"},
		{"unlock of another lock", "mu.Lock(); x := shared.n; shared.rw.Unlock(); fmt.Fprintf(w, \"%d\", x)"},
		{"nested locks", "mu.Lock(); shared.rw.RLock(); x := shared.n; shared.rw.RUnlock(); mu.Unlock(); fmt.Fprintf(w, \"%d\", x)"},
		{"wait in a section", "mu.Lock(); <-r.Context().Done(); mu.Unlock()"},
		{"receive in a section", "mu.Lock(); x := <-events; mu.Unlock(); fmt.Fprintf(w, \"%d\", x)"},
		{"write of the response in a section", "mu.Lock(); x := shared.n; fmt.Fprintf(w, \"%d\", x); mu.Unlock()"},
		{"return in a section", "mu.Lock(); if shared.n > 0 { return }; mu.Unlock()"},
		{"deferred unlock", "mu.Lock(); defer mu.Unlock()"},
		{"test of a read value", "x := shared.n; if x > 0 { return }"},
		{"read in a condition", "if shared.n > 0 { return }"},
		{"read as an argument", "fmt.Fprintf(w, \"%d\", shared.n)"},
		{"read value to a channel", "x := shared.n; events <- x"},
		{"read value to memory", "x := shared.n; shared.n = x"},
		{"change of a read value", "x := shared.n; x++; fmt.Fprintf(w, \"%d\", x)"},
		{"named type", "x := shared.name; fmt.Fprintf(w, \"%s\", x)"},
		{"pointer", "x := shared.p; fmt.Fprintf(w, \"%p\", x)"},
		{"struct", "x := shared; fmt.Fprintf(w, \"%v\", x)"},
		{"slice element", "x := shared.xs[0]; fmt.Fprintf(w, \"%d\", x)"},
		{"sum", "x := shared.n + 1; fmt.Fprintf(w, \"%d\", x)"},
		{"call", "x := message(); w.Write([]byte(x))"},
		{"copy of a text", "x := r.PathValue(\"a\"); y := x; w.Write([]byte(y))"},
		{"package variable", "x := status; fmt.Fprintf(w, \"%d\", x)"},
		{"address", "x := &shared.n; fmt.Fprintf(w, \"%d\", *x)"},
		{"read into an old variable", "x := shared.n; x = shared.n; fmt.Fprintf(w, \"%d\", x)"},
		{"format from a number", "x := shared.n; fmt.Fprintf(w, message(), x)"},
		{"node of a changed variable", "e := nodes[\"a\"]; e = shared; x := e.n; fmt.Fprintf(w, \"%d\", x)"},
		{"node into an old variable", "var e *sharedState; e = nodes[\"a\"]; x := e.n; fmt.Fprintf(w, \"%d\", x)"},
		{"node escapes", "e := nodes[\"a\"]; all <- e"},
		{"node to a function", "e := nodes[\"a\"]; use(e)"},
		{"copy of a node", "e := nodes[\"a\"]; f := e; x := f.n; fmt.Fprintf(w, \"%d\", x)"},
		{"write of a node", "e := nodes[\"a\"]; e.n = 1"},
		{"write of the map", "nodes[\"a\"] = shared"},
		{"delete from the map", "delete(nodes, \"a\")"},
		{"node read in the section of another lock", "mu.Lock(); e := nodes[\"a\"]; x := e.n; mu.Unlock(); fmt.Fprintf(w, \"%d\", x)"},
		{"old node in the section of another lock", "e := nodes[\"a\"]; mu.Lock(); x := e.n; mu.Unlock(); fmt.Fprintf(w, \"%d\", x)"},
		{"node in the section of another node", "e := nodes[\"a\"]; f := nodes[\"b\"]; e.rw.RLock(); x := f.n; e.rw.RUnlock(); fmt.Fprintf(w, \"%d\", x)"},
		{"node written under its lock", "e := nodes[\"a\"]; e.rw.Lock(); e.n = 1; e.rw.Unlock()"},
		{"computed key", "e := nodes[message()]; x := e.n; fmt.Fprintf(w, \"%d\", x)"},
		{"key from memory", "e := nodes[shared.key]; x := e.n; fmt.Fprintf(w, \"%d\", x)"},
		{"node test", "e := nodes[\"a\"]; if e != nil { return }"},
		{"range over the map", "for _, e := range nodes { x := e.n; fmt.Fprintf(w, \"%d\", x) }"},
		{"map in another variable", "m2 := nodes; e := m2[\"a\"]; x := e.n; fmt.Fprintf(w, \"%d\", x)"},
		{"found and more", "_, ok := nodes[\"a\"]; if ok && status > 0 { return }"},
		{"found into memory", "_, ok := nodes[\"a\"]; flag = ok"},
		{"package map", "e := table[\"a\"]; x := e.n; fmt.Fprintf(w, \"%d\", x)"},
		{"length of the map", "x := len(nodes); fmt.Fprintf(w, \"%d\", x)"},
		{"path of a sum", "f, _ := os.Open(shared.key + \"x\"); f.Close()"},
		{"path of a call", "f, _ := os.Open(clean(shared.key)); f.Close()"},
		{"path in a section", "mu.Lock(); f, _ := os.Open(shared.key); mu.Unlock(); f.Close()"},
		{"unused file in a section", "mu.Lock(); _, _ = os.Open(shared.key); mu.Unlock()"},
		{"path of a copied text", "x := shared.key; f, _ := os.Open(x); f.Close()"},
		{"path of an element", "f, _ := os.Open(names[0]); f.Close()"},
		{"path of a package variable", "f, _ := os.Open(root); f.Close()"},
		{"create the file of a node", "f, _ := os.Create(shared.key); f.Close()"},
		{"stat of captured memory", "_, _ = os.Stat(shared.key)"},
		{"format method", "fmt.Fprintf(w, \"%s\", text(\"x\"))"},
	}
	// Check the cases in one package so net/http need only be loaded once.
	var src strings.Builder
	src.WriteString(`package handlers
import "net/http"
import "fmt"
import "os"
import "time"
import "context"
import "bufio"
import "sync"
type sharedState struct { rw sync.RWMutex; n int; name text; p *int; xs []int; key string }
var table map[string]*sharedState
func use(*sharedState) { status++ }
var root string
func clean(s string) string { status++; return s }
var file *os.File
var scan *bufio.Scanner
func split(d []byte, end bool) (int, []byte, error) { status++; return 0, nil, nil }
func delay() time.Duration { status++; return 1 }
func (fakeOS) After(int) chan int { status++; return nil }
var global error
var request *http.Request
type fakeOS struct{}
func (fakeOS) Stat(string) (int, error) { status++; return 0, nil }
var other http.ResponseWriter
var status int
type text string
type Flusher interface { Flush(); Missing() }
type fake struct { http.ResponseWriter }
func (*fake) Flush() { status++ }
func (t text) String() string { status++; return "x" }
func message() string { status++; return "x" }
//lean:system
func Run() {
	counter := 0
	var captured error
	_ = captured
	events := make(chan int)
	base := context.Background()
	_, _ = events, base
	shared := &sharedState{}
	shared.n = 1
	nodes := map[string]*sharedState{"a": shared}
	all := make(chan *sharedState)
	flag := false
	_, _, _ = nodes, all, flag
	names := []string{"x"}
	_ = names
	var mu sync.Mutex
	mu.Lock()
	mu.Unlock()
	var captured2 *os.File
	_ = captured2
	m := http.NewServeMux()
`)
	first := strings.Count(src.String(), "\n") + 1
	for i, tc := range cases {
		fmt.Fprintf(&src, "m.HandleFunc(\"/%d\", func(w http.ResponseWriter, r *http.Request) { %s })\n", i, tc.body)
	}
	src.WriteString(`
	s := &http.Server{Handler: m}
	_ = s.ListenAndServe()
}`)
	_, err := Sources(map[string][]byte{"handler.go": []byte(src.String())}, Options{})
	if err == nil {
		t.Fatal("accepted unchecked handlers")
	}
	messages := strings.Split(err.Error(), "\n")
	for i, tc := range cases {
		found := false
		for _, msg := range messages {
			if strings.HasPrefix(msg, fmt.Sprintf("handler.go:%d:", first+i)) && strings.Contains(msg, "HTTP handler statement") {
				found = true
				break
			}
		}
		if !found {
			t.Errorf("%s: missing handler rejection at line %d: %v", tc.name, first+i, err)
		}
	}
}
