package translate

import (
	"strings"
	"testing"
)

// The map of the streams and its Range have one shape. In another one the
// program could wait for a request, count the requests or see what they do.
func TestHTTPStreamShapes(t *testing.T) {
	const send = `streams.Range(func(key, value any) bool { select { case value.(chan *node) <- e: default: }; return true })`
	const src = `package handlers
import ("fmt"; "math/rand"; "net/http"; "sync"; "sync/atomic")
type node struct { n int }
type named chan *node
func use(*sync.Map) {}
func count() int { return 1 }
func next() *node { return &node{} }
//lean:system
func Run() {
	f := 0
	var mu sync.Mutex
	var total atomic.Int64
	ints := make(chan int, 1)
	all := map[string]*node{"a": &node{}}
	streams := &sync.Map{}
	go func() { e := &node{}; e.n = 1; SEND }()
	PROGRAM
	f++
	ints <- 1
	_, _ = all, total.Load()
	mu.Lock(); mu.Unlock()
	m := http.NewServeMux()
	m.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
		id := rand.Int()
		stream := make(chan *node, 1)
		STORE
		select { case v := <-stream: x := v.n; fmt.Fprintf(w, "%d", x); default: }
		streams.Delete(id)
	})
	s := &http.Server{Handler: m}
	_ = s.ListenAndServe()
}`
	const store = `streams.Store(id, stream)`
	base := strings.NewReplacer("SEND", send, "PROGRAM", "", "STORE", store).Replace(src)
	if _, err := Sources(map[string][]byte{"handler.go": []byte(base)}, Options{}); err != nil {
		t.Fatalf("the shape of Kit: %v", err)
	}
	for _, tc := range []struct{ name, send, program, store string }{
		{"no default", strings.Replace(send, "default: ", "", 1), "", store},
		{"receive for the default", strings.Replace(send, "default: ", "case <-ints: ", 1), "", store},
		{"send with no select", `streams.Range(func(key, value any) bool { value.(chan *node) <- e; return true })`, "", store},
		{"code in the default", strings.Replace(send, "default: ", "default: f++ ", 1), "", store},
		{"code after a send", strings.Replace(send, "- e: ", "- e: f++; ", 1), "", store},
		{"stop at the first", strings.Replace(send, "return true", "return false", 1), "", store},
		{"computed return", strings.Replace(send, "return true", "return f == 0", 1), "", store},
		{"count", strings.Replace(send, "return true", "f++; return true", 1), "", store},
		{"code before", strings.Replace(send, "select {", "f++; select {", 1), "", store},
		{"another type", strings.Replace(send, "chan *node) <- e", "chan int) <- 1", 1), "", store},
		{"receive in the Range", strings.Replace(send, "value.(chan *node) <- e", "<-value.(chan *node)", 1), "", store},
		{"send-only channel", strings.Replace(send, "chan *node)", "chan<- *node)", 1), "", store},
		{"value with a call", strings.Replace(send, "- e", "- next()", 1), "", store},
		{"value with a call in it", strings.Replace(send, "- e", "- &node{n: count()}", 1), "", store},
		{"value with an atomic", strings.Replace(send, "- e", "- &node{n: int(total.Add(1))}", 1), "", store},
		{"value from a channel", strings.Replace(send, "- e", "- &node{n: <-ints}", 1), "", store},
		{"key as the channel", strings.Replace(send, "value.(", "key.(", 1), "", store},
		{"third case", strings.Replace(send, "default: ", "case <-make(chan int): default: ", 1), "", store},
		{"store of the program", send, `streams.Store(1, make(chan *node))`, store},
		{"load of the program", send, `_, _ = streams.Load(1)`, store},
		{"delete of the program", send, `streams.Delete(1)`, store},
		{"map to a function", send, `use(streams)`, store},
		{"second name", send, `other := streams; other.Clear()`, store},
		{"new map", send, `streams = &sync.Map{}`, store},
		{"method value", send, `g := streams.Range; g(nil)`, store},
		{"load in a handler", send, "", `streams.Store(id, stream); _, _ = streams.Load(id)`},
		{"range in a handler", send, "", `streams.Store(id, stream); ` + strings.Replace(send, "- e", "- &node{}", 1)},
		{"store of another value", send, "", `streams.Store(id, 1)`},
		{"store of another type", send, "", `streams.Store(id, make(chan int))`},
		{"stream of another type", send, "", `other := make(chan int, 1); streams.Store(2, other); streams.Store(id, stream)`},
		{"store of a named type", send, "", `streams.Store(id, named(stream))`},
		{"store of a new channel", send, "", `streams.Store(id, make(chan *node))`},
		{"store with a key that can panic", send, "", `streams.Store([]int{1}, stream)`},
		{"store in a goroutine", send, "", `go streams.Store(id, stream)`},
		{"close", send, "", `streams.Store(id, stream); close(stream)`},
		{"send in a handler", send, "", `streams.Store(id, stream); stream <- &node{}`},
		{"store with a lock", send, "", `mu.Lock(); streams.Store(id, stream); mu.Unlock()`},
		{"event with a lock", send, "", `streams.Store(id, stream); mu.Lock(); v2 := <-stream; mu.Unlock(); fmt.Fprintf(w, "%d", v2.n)`},
		{"nodes of the start with a lock", send, "", `mu.Lock(); for _, n := range all { stream <- n }; mu.Unlock(); streams.Store(id, stream)`},
		{"event with ok", send, "", `streams.Store(id, stream); v2, ok := <-stream; if ok { fmt.Fprintf(w, "%d", v2.n) }`},
		{"event of no variable", send, "", `streams.Store(id, stream); <-stream`},
		{"new value for an event", send, "", `streams.Store(id, stream); v2 := <-stream; v2 = all["a"]; fmt.Fprintf(w, "%d", v2.n)`},
		{"write of an event", send, "", `streams.Store(id, stream); v2 := <-stream; v2.n = 1`},
		{"new value for a stream", send, "", `streams.Store(id, stream); stream = make(chan *node)`},
		{"nodes of the start with more code", send, "", `for _, n := range all { stream <- n; fmt.Fprint(w, "x") }; streams.Store(id, stream)`},
		{"stream escapes", send, "", `streams.Store(id, stream); other := stream; close(other)`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			res, err := Sources(map[string][]byte{"handler.go": []byte(strings.NewReplacer("SEND", tc.send, "PROGRAM", tc.program, "STORE", tc.store).Replace(src))}, Options{})
			if err == nil || strings.Contains(err.Error(), "declared and not used") || !strings.Contains(err.Error(), "unsupported") {
				t.Errorf("accepted: %v, error: %v", res != nil, err)
			}
		})
	}
}
