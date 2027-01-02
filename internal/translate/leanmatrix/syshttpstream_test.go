package leanmatrix

import (
	"fmt"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

const streamSource = `package handlers
import (
	"fmt"
	"math/rand"
	"net/http"
	"sync"
)
type node struct {
	mu sync.RWMutex
	n  int
	s  string
}
//lean:system
func Run() {
	first := &node{}
	second := &node{}
	nodes := map[string]*node{"a": first}
	streams := &sync.Map{}
	PROGRAM
	m := http.NewServeMux()
	m.HandleFunc("/events", func(w http.ResponseWriter, r *http.Request) {
		id := rand.Int()
		stream := make(chan *node, 100)
		SEED
		streams.Store(id, stream)
		defer func() {
			streams.Delete(id)
		}()
		w.Header().Set("Content-Type", "text/event-stream")
		for {
			select {
			case <-r.Context().Done():
				return
			case event := <-stream:
				READ
				_, err := fmt.Fprintf(w, "data: %d", x)
				if err != nil {
					return
				}
				w.(http.Flusher).Flush()
			}
		}
	})
	s := &http.Server{Handler: m}
	_ = s.ListenAndServe()
	AFTER
	second.n = second.n + len(nodes)
}`

// The program sends events to the requests in the shape of Kit. A write of a node
// that an event has is a race with a read of a request, if it can come after the
// send.
func TestHTTPHandlerStream(t *testing.T) {
	const (
		send   = `streams.Range(func(key, value any) bool { select { case value.(chan *node) <- e: default: }; return true })`
		seed   = `for _, n := range nodes { stream <- n }`
		plain  = `x := event.n`
		locked = `event.mu.RLock(); x := event.n; event.mu.RUnlock()`
	)
	for _, tc := range []struct {
		name, program, seed, read, after string
		raced                            bool
	}{
		{name: "write after the send", program: `go func() { e := &node{}; ` + send + `; e.n = 1 }()`, read: plain, raced: true},
		{name: "write before the send", program: `go func() { e := &node{}; e.n = 1; ` + send + ` }()`, read: plain},
		{name: "write of another field", program: `go func() { e := &node{}; ` + send + `; e.s = "x" }()`, read: plain},
		{name: "write with the lock", program: `go func() { e := &node{}; ` + send + `; e.mu.Lock(); e.n = 1; e.mu.Unlock() }()`, read: locked},
		{name: "write with no lock", program: `go func() { e := &node{}; ` + send + `; e.n = 1 }()`, read: locked, raced: true},
		{name: "second of two events", program: `go func() { e := &node{}; ` + send + `; e2 := &node{}; ` + strings.Replace(send, "- e", "- e2", 1) + `; e2.n = 1 }()`, read: plain, raced: true},
		{name: "first of two events", program: `go func() { f := &node{}; e := f; ` + send + `; g := &node{}; h := g; ` + strings.Replace(send, "- e", "- h", 1) + `; f.n = 1 }()`, read: plain, raced: true},
		{name: "node of the start", program: `go func() { e := &node{}; ` + send + ` }()`, seed: seed, read: plain, after: `first.n = 1`, raced: true},
		{name: "no node of the start", program: `go func() { e := &node{}; ` + send + ` }()`, read: plain, after: `first.n = 1`},
		{name: "node that no stream has", program: `go func() { e := &node{}; ` + send + ` }()`, seed: seed, read: plain, after: `second.n = 1`},
		{name: "map of the start", program: `go func() { e := &node{}; ` + send + ` }()`, seed: seed, read: `x := event.n`, after: `nodes["b"] = second`, raced: true},
		{name: "event of a loop", program: `go func() { for i := 0; i < 2; i++ { e := &node{}; ` + send + `; e.n = i } }()`, read: plain, raced: true},
		{name: "node of the start with no event", program: ``, seed: seed, read: plain, after: `first.n = 1`, raced: true},
		{name: "event after the nodes of the start", program: `go func() { e := &node{}; ` + send + `; e.n = 1 }()`, seed: seed, read: plain, raced: true},
		{name: "stream in two maps", program: `other := &sync.Map{}; go func() { e := first; ` + strings.Replace(send, "streams", "other", 1) + ` }()`, seed: `other.Store(2, stream)`, read: plain, after: `first.n = 1`, raced: true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			src := strings.NewReplacer("PROGRAM", tc.program, "SEED", tc.seed, "READ", tc.read, "AFTER", tc.after).Replace(streamSource)
			checkStream(t, src, tc.raced)
		})
	}
}

// An event that is a text or a number shares nothing. A second handler and a
// second map have their own events.
func TestHTTPHandlerStreams(t *testing.T) {
	const src = `package handlers
import ("fmt"; "net/http"; "sync")
type node struct { n int; s string }
//lean:system
func Run() {
	streams := &sync.Map{}
	texts := &sync.Map{}
	numbers := &sync.Map{}
	go func() {
		e := &node{}
		text := "start"
		streams.Range(func(_, value any) bool { select { case value.(chan *node) <- e: default: }; return true })
		texts.Range(func(_, value any) bool { select { default: case value.(chan string) <- text: }; return true })
		numbers.Range(func(_, value any) bool { select { case value.(chan int) <- 3: default: }; return true })
		WRITE
	}()
	m := http.NewServeMux()
	m.HandleFunc("/events/{id}", func(w http.ResponseWriter, r *http.Request) {
		id := r.PathValue("id")
		stream := make(chan *node)
		streams.Store(id, stream)
		defer streams.Delete(id)
		e := <-stream
		n := e.n
		fmt.Fprintf(w, "%d", n)
	})
	m.HandleFunc("/texts", func(w http.ResponseWriter, r *http.Request) {
		text := make(chan string, 1)
		number := make(chan int, 1)
		texts.Store("text", text)
		numbers.Store(1, number)
		select {
		case s := <-text:
			fmt.Fprintf(w, "%s", s)
		case n := <-number:
			fmt.Fprintf(w, "%d", n)
		}
		texts.Delete("text")
	})
	s := &http.Server{Handler: m}
	_ = s.ListenAndServe()
}`
	for _, tc := range []struct {
		name, write string
		raced       bool
	}{
		{name: "write", write: `e.n = 1`, raced: true},
		{name: "write of the text", write: `text = "end"`},
		{name: "write of another field", write: `e.s = text`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			src := strings.NewReplacer("WRITE", tc.write).Replace(src)
			checkStream(t, src, tc.raced)
		})
	}
}

func checkStream(t *testing.T, src string, raced bool) {
	t.Helper()
	checkStates(t, src, raced, 6000)
}

func checkStates(t *testing.T, src string, raced bool, limit int) {
	t.Helper()
	res, err := translate.Sources(map[string][]byte{"handler.go": []byte(src)}, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	checkHTTPSystemLean(t, res.Gen+fmt.Sprintf(`
open Go2Lean.Conc
#eval show IO Unit from do
  let sys := handlers.Run.system
  let (states, edges) := graph sys %d
  unless edges.isSome do throw (IO.userError "too many states")
  if states.any (fun st => st.panicked) then throw (IO.userError "a panic")
  unless states.any (mainDone sys) do throw (IO.userError "the program cannot end")
  unless states.any (fun st => cellRaced sys st) == %t do throw (IO.userError "wrong race result")
`, limit, raced))
}
