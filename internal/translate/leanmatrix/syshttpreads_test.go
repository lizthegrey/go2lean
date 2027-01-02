package leanmatrix

import (
	"fmt"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// The reads of a handler are in a goroutine of their own: a write that a
// request can see is a race, also after ListenAndServe has returned, and a
// deadlock of the rest of the program does not hide behind the requests.
func TestHTTPHandlerReads(t *testing.T) {
	const find = `k := r.PathValue("k"); e, ok := table[k]; if !ok { http.Error(w, "no", 404); return }; `
	const nested = `e := table["a"]; e.mu.RLock(); f := table["b"]; e.mu.RUnlock(); `
	open := func(path string) string {
		return `f, err := os.Open(` + path + `); if err != nil { return }; f.Close(); fmt.Fprintf(w, "x")`
	}
	const locked = `mu.Lock(); n := c.n; mu.Unlock(); fmt.Fprintf(w, "%d", n)`
	for _, tc := range []struct {
		name, handler, before, after string
		raced, stuck, refused        bool
	}{
		{name: "write during requests", handler: `n := c.n; fmt.Fprintf(w, "%d", n)`, before: `go func() { c.n = 1 }()`, raced: true},
		{name: "write after the server", handler: `n := c.n; fmt.Fprintf(w, "%d", n)`, after: `c.n = 1`, raced: true},
		{name: "write before the server", handler: `n := c.n; fmt.Fprintf(w, "%d", n)`, before: `c.n = 1`},
		{name: "variable", handler: `n := plain; fmt.Fprintf(w, "%d", n)`, after: `plain = 2`, raced: true},
		{name: "read of a constant variable", handler: `n := fixed; fmt.Fprintf(w, "%s", n)`},
		{name: "in a loop", handler: `for { select { case <-r.Context().Done(): return; default: }; s := c.s; fmt.Fprintf(w, "%s", s) }`, after: `c.s = "x"`, raced: true},
		{name: "in a select", handler: `select { case <-r.Context().Done(): n := c.n; fmt.Fprintf(w, "%d", n); default: }`, after: `c.n = 1`, raced: true},
		{name: "in a branch", handler: `_, err := w.Write([]byte("x")); if err != nil { ok := c.ok; fmt.Fprintf(w, "%t", ok) }`, after: `c.ok = true`, raced: true},
		{name: "second read", handler: `s := c.s; fmt.Fprintf(w, "%s", s); n := c.n; fmt.Fprintf(w, "%d", n)`, after: `c.n = 1`, raced: true},
		{name: "first of two reads", handler: `n := c.n; fmt.Fprintf(w, "%d", n); s := c.s; fmt.Fprintf(w, "%s", s)`, after: `c.n = 1`, raced: true},
		{name: "node", handler: find + `n := e.n; fmt.Fprintf(w, "%d", n)`, after: `c.n = 1`, raced: true},
		{name: "other node", handler: find + `n := e.n; fmt.Fprintf(w, "%d", n)`, after: `other.n = 1`, raced: true},
		{name: "node that is not in the map", handler: find + `n := e.n; fmt.Fprintf(w, "%d", n)`, after: `loose.n = 1`},
		{name: "other field of a node", handler: find + `n := e.n; fmt.Fprintf(w, "%d", n)`, after: `c.s = "x"`},
		{name: "node with its lock", handler: find + `e.mu.RLock(); n := e.n; e.mu.RUnlock(); fmt.Fprintf(w, "%d", n)`, after: `c.mu.Lock(); c.n = 1; c.mu.Unlock()`},
		{name: "node with the lock of another", handler: find + `e.mu.RLock(); n := e.n; e.mu.RUnlock(); fmt.Fprintf(w, "%d", n)`, after: `c.mu.Lock(); other.n = 1; c.mu.Unlock()`, raced: true},
		{name: "map with a lock", handler: `k := r.PathValue("k"); mu.Lock(); _, ok := table[k]; mu.Unlock(); if ok { return }; fmt.Fprint(w, "x")`, refused: true},
		{name: "changed map with a lock", handler: `k := r.PathValue("k"); mu.Lock(); _, ok := table[k]; mu.Unlock(); if ok { return }; fmt.Fprintf(w, "x")`, after: `mu.Lock(); table["c"] = loose; mu.Unlock()`},
		{name: "changed map with no lock", handler: `k := r.PathValue("k"); _, ok := table[k]; if ok { return }; fmt.Fprintf(w, "x")`, after: `mu.Lock(); table["c"] = loose; mu.Unlock()`, raced: true},
		{name: "node that the map lost", handler: `mu.Lock(); e := table["a"]; mu.Unlock(); n := e.n; fmt.Fprintf(w, "%d", n)`, after: `mu.Lock(); old := table["a"]; table["a"] = loose; mu.Unlock(); if old != nil { old.n = 7 }`, raced: true},
		{name: "node that nobody finds", handler: `mu.Lock(); e := table["a"]; mu.Unlock(); e.mu.RLock(); n := e.n; e.mu.RUnlock(); fmt.Fprintf(w, "%d", n)`, after: `mu.Lock(); table["a"] = nil; mu.Unlock()`},
		{name: "section with no read", handler: `mu.Lock(); e := table["a"]; mu.Unlock(); e.mu.RLock(); e.mu.RUnlock(); fmt.Fprintf(w, "x")`, after: `mu.Lock(); table["a"] = nil; mu.Unlock()`},
		{name: "node found in the section of a node", handler: nested + `x := f.n; fmt.Fprintf(w, "%d", x)`, after: `other.n = 7`, raced: true},
		{name: "other field of a node found in a section", handler: nested + `x := f.n; fmt.Fprintf(w, "%d", x)`, after: `other.s = "x"`},
		{name: "map read in the section of a node", handler: nested + `x := f.n; fmt.Fprintf(w, "%d", x)`, after: `table["c"] = loose`, raced: true},
		{name: "read in the section of a node", handler: `e := table["a"]; e.mu.RLock(); y := e.n; f := table["b"]; e.mu.RUnlock(); x := f.ok; fmt.Fprintf(w, "%d %t", y, x)`, after: `c.n = 7`, raced: true},
		{name: "third node", handler: nested + `f.mu.RLock(); g := table["a"]; f.mu.RUnlock(); x := g.n; fmt.Fprintf(w, "%d", x)`, after: `c.n = 7`, raced: true},
		{name: "path of a node", handler: find + open("e.s"), after: `c.s = "x"`, raced: true},
		{name: "path of a node and another field", handler: find + open("e.s"), after: `c.n = 1`},
		{name: "path of a node that the map lost", handler: `mu.Lock(); e := table["a"]; mu.Unlock(); ` + open("e.s"), after: `mu.Lock(); old := table["a"]; table["a"] = loose; mu.Unlock(); if old != nil { old.s = "x" }`, raced: true},
		{name: "path of a struct", handler: open("c.s"), after: `c.s = "x"`, raced: true},
		{name: "path of a variable", handler: open("fixed"), after: `fixed = "y"`, raced: true},
		{name: "path after another read", handler: `x := c.n; fmt.Fprintf(w, "%d", x); ` + open("c.s"), after: `c.n = 1`, raced: true},
		{name: "second handler", handler: `s := c.s; fmt.Fprintf(w, "%s", s) }); m.HandleFunc("/b", func(w http.ResponseWriter, r *http.Request) { n := c.n; fmt.Fprintf(w, "%d", n)`, after: `c.n = 1`, raced: true},
		{name: "locked", handler: locked, before: `go func() { mu.Lock(); c.n = 1; mu.Unlock() }()`, after: `mu.Lock(); c.n++; mu.Unlock()`},
		{name: "read lock", handler: `c.mu.RLock(); n := c.n; s := c.s; c.mu.RUnlock(); fmt.Fprintf(w, "%d %s", n, s)`, after: `c.mu.Lock(); c.n = 1; c.s = "x"; c.mu.Unlock()`},
		{name: "other lock", handler: locked, after: `c.mu.Lock(); c.n = 1; c.mu.Unlock()`, raced: true},
		{name: "writer with a read lock", handler: `c.mu.RLock(); n := c.n; c.mu.RUnlock(); fmt.Fprintf(w, "%d", n)`, after: `c.mu.RLock(); c.n = 1; c.mu.RUnlock()`, raced: true},
		{name: "write after a failed shutdown", handler: `n := c.n; fmt.Fprintf(w, "%d", n)`, before: `go func() { ctx, cancel := context.WithCancel(context.Background()); cancel(); if err := s.Shutdown(ctx); err != nil { c.n = 1 } }()`, raced: true},
		{name: "shutdown with the lock of a request", handler: locked, before: `go func() { mu.Lock(); _ = s.Shutdown(context.Background()); mu.Unlock() }()`, after: `mu.Lock()`, stuck: true},
		{name: "writer that waits for a read lock", handler: `c.mu.RLock(); n := c.n; c.mu.RUnlock(); fmt.Fprintf(w, "%d", n)`, before: `go func() { c.mu.Lock(); c.n = 1; c.mu.Unlock() }()`, after: `c.mu.RLock(); n := c.n; c.mu.RUnlock(); _ = n`},
		{name: "deadlock after the server", handler: `n := c.n; fmt.Fprintf(w, "%d", n)`, after: `<-never`, stuck: true},
		{name: "lock that is never free", handler: locked, before: `mu.Lock()`, after: `mu.Lock()`, stuck: true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			table, osImport := "", ""
			if strings.Contains(tc.handler, "os.") {
				osImport = "\"os\"\n"
			}
			if strings.Contains(tc.handler, "table[") {
				table = `table := map[string]*state{"a": c, "b": other}`
			}
			src := `package handlers
import (
	"context"
	"fmt"
	"net/http"
	"sync"
` + osImport + `)
type state struct {
	mu sync.RWMutex
	n  int
	s  string
	ok bool
}
//lean:system
func Run() {
	c := &state{}
	c.n = 0
	other := &state{}
	loose := &state{}
	other.n, loose.n = 0, 0
	` + table + `
	var mu sync.Mutex
	never := make(chan int)
	plain, fixed := 1, "x"
	_, _, _, _ = plain, fixed, never, context.Background()
	mu.Lock()
	mu.Unlock()
	m := http.NewServeMux()
	m.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) { ` + tc.handler + ` })
	s := &http.Server{Handler: m}
	` + tc.before + `
	_ = s.ListenAndServe()
	` + tc.after + `
}`
			res, err := translate.Sources(map[string][]byte{"handler.go": []byte(src)}, translate.Options{})
			if tc.refused {
				if err == nil {
					t.Fatal("accepted")
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			checkHTTPSystemLean(t, res.Gen+fmt.Sprintf(`
open Go2Lean.Conc
#eval show IO Unit from do
  let sys := handlers.Run.system
  let (states, edges) := graph sys 4000
  unless edges.isSome do throw (IO.userError "too many states")
  if states.any (fun st => st.panicked) then throw (IO.userError "a panic")
  unless states.any (fun st => cellRaced sys st) == %t do throw (IO.userError "wrong race result")
  -- With the goroutine of the reads: the server was registered.
  unless states.any (fun st => deadlocked sys st && st.procs.length > 1) || !%t do throw (IO.userError "the deadlock is hidden")
`, tc.raced, tc.stuck))
		})
	}
}

// A captured pointer that the program assigns can point to another object when a
// request reads through it.
func TestHTTPHandlerReadsThroughFixedPointer(t *testing.T) {
	const src = `package handlers
import (
	"fmt"
	"net/http"
)
type state struct{ n int }
//lean:system
func Run() {
	c := &state{}
	m := http.NewServeMux()
	m.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) { n := c.n; fmt.Fprintf(w, "%d", n) })
	s := &http.Server{Handler: m}
	c = &state{}
	_ = s.ListenAndServe()
}`
	_, err := translate.Sources(map[string][]byte{"handler.go": []byte(src)}, translate.Options{})
	if err == nil || !strings.Contains(err.Error(), "the variable c in a function literal, which the program assigns after its declaration") {
		t.Errorf("%v, want a refusal of the assignment of c", err)
	}
}

// The goroutine of the reads stands for any number of requests only if no other
// goroutine can tell that it waited for a lock (syshttpreads.go).
func TestHTTPHandlerReadsNeedNoTryLock(t *testing.T) {
	for _, lock := range []string{"Mutex", "RWMutex"} {
		src := `package handlers
import (
	"net/http"
	"sync"
)
//lean:system
func Run() {
	var mu sync.` + lock + `
	m := http.NewServeMux()
	s := &http.Server{Handler: m}
	go func() {
		if mu.TryLock() {
			mu.Unlock()
		}
	}()
	_ = s.ListenAndServe()
}`
		_, err := translate.Sources(map[string][]byte{"handler.go": []byte(src)}, translate.Options{})
		if err == nil || !strings.Contains(err.Error(), "TryLock") {
			t.Errorf("sync.%s: %v, want a refusal of TryLock", lock, err)
		}
	}
}

// The errors of a server are unknown, and its strings are not. So a program with
// a server can have a map with strings as keys if it builds no text itself.
func TestHTTPSystemStringKeys(t *testing.T) {
	const refused = "a map with strings as keys"
	for _, tc := range []struct{ name, addr, rest, want string }{
		{`"b"`, `":80"`, "", ""},
		{`fmt.Sprintf("%d", 1)`, `":80"`, "", refused},
		{`"b"`, `fmt.Sprintf("localhost:%d", port)`, "", ""},
		{`"b"`, `fmt.Sprintf("localhost:%d", port)`, `log.Printf("on http://%s", s.Addr); fmt.Println(s.Addr)`, ""},
		{`"b"`, `(host + ":" + "80")`, "", ""},
		{`s.Addr`, `fmt.Sprintf("localhost:%d", port)`, "", refused},
		{`"b"`, `fmt.Sprintf("localhost:%d", port)`, `if s.Addr == "x" { panic("x") }`, refused},
		{`"b"`, `fmt.Sprintf("localhost:%d", port)`, `a := s.Addr; fmt.Println(a)`, refused},
		{`"b"`, `fmt.Sprintf("localhost:%d", port)`, `fmt.Println(s.Addr == "x")`, refused},
		{`"b"`, `pick(fmt.Sprintf("localhost:%d", port))`, "", refused},
		{`"b"`, `fmt.Sprintf("localhost:%d", counts[fmt.Sprint(port)])`, "", refused},
		{`"b"`, `host + fmt.Sprint(port)`, "", refused},
	} {
		src := `package handlers
import (
	"fmt"
	"log"
	"net/http"
)
var _ = log.Lshortfile
func pick(s string) string { return s }
//lean:system
func Run() {
	port, host := 80, "h"
	fmt.Println(port, host)
	counts := map[string]int{"a": 1}
	m := http.NewServeMux()
	s := &http.Server{Handler: m, Addr: ` + tc.addr + `}
	counts[` + tc.name + `] = 2
	fmt.Println(counts["a"])
	` + tc.rest + `
	_ = s.ListenAndServe()
}`
		_, err := translate.Sources(map[string][]byte{"handler.go": []byte(src)}, translate.Options{})
		if tc.want == "" && err != nil || tc.want != "" && (err == nil || !strings.Contains(err.Error(), tc.want)) {
			t.Errorf("key %s, address %s, then %q: %v, want %q", tc.name, tc.addr, tc.rest, err, tc.want)
		}
	}
}

// A handler can test the ok of a lookup, and not use a call as the key.
func TestHTTPHandlerFindsNode(t *testing.T) {
	const src = `package handlers
import "net/http"
type state struct{ n int }
//lean:system
func Run() {
	table := map[string]*state{"a": &state{}}
	m := http.NewServeMux()
	m.HandleFunc("/node/{k}", func(w http.ResponseWriter, r *http.Request) {
		_, ok := table[r.PathValue("k")]
		if ok { return }
		k := r.PathValue("k")
		_, ok2 := table[k]
		if !ok2 {
			_, absent := w.Write([]byte("x"))
			if absent != nil { return }
			if ok2 {
				_, both := w.Write([]byte("x"))
				if both != nil { return }
			}
			return
		}
		if ok2 {
			_, present := w.Write([]byte("x"))
			if present != nil { return }
		} else {
			_, neither := w.Write([]byte("x"))
			if neither != nil { return }
		}
	})
	s := &http.Server{Handler: m}
	_ = s.ListenAndServe()
}`
	fixed := strings.Replace(src, "		_, ok := table[r.PathValue(\"k\")]\n		if ok { return }\n", "", 1)
	if _, err := translate.Sources(map[string][]byte{"handler.go": []byte(src)}, translate.Options{}); err == nil {
		t.Error("accepted a call in a key")
	}
	checkStates(t, fixed, false, 400)
	// Only the lookup is a step of the model.
	res, err := translate.Sources(map[string][]byte{"handler.go": []byte(fixed)}, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	for _, name := range []string{"absent", "both", "present", "neither"} {
		before, _, _ := strings.Cut(fixed, "_, "+name+" :=")
		if strings.Contains(res.Gen, fmt.Sprintf(`"handler.go:%d"`, strings.Count(before, "\n")+1)) {
			t.Errorf("the model has the write of %s", name)
		}
	}
}

// The handler of /logs/{task} in Kit at 97fa6a4 (internal/server.go), word for
// word, with the address and the log of its server. The program can write the
// path of a node before the server, and not after it.
func TestHTTPKitLogs(t *testing.T) {
	const handler = `
	mux.HandleFunc("/logs/{task}", func(w http.ResponseWriter, r *http.Request) {
		task := r.PathValue("task")
		node, ok := dag.Nodes[task]
		if !ok {
			http.Error(w, "task not found", http.StatusNotFound)
			return
		}
		file, err := os.Open(node.logFile)
		if err != nil {
			http.Error(w, err.Error(), http.StatusInternalServerError)
			return
		}
		defer file.Close()

		w.Header().Set("Content-Type", "text/event-stream")

		for {
			scanner := bufio.NewScanner(file)
			for scanner.Scan() {
				line := scanner.Text()
				_, err := fmt.Fprintf(w, "data: %s\n\n", line)
				if err != nil {
					http.Error(w, err.Error(), http.StatusInternalServerError)
					return
				}
				w.(http.Flusher).Flush()
			}

			if err := scanner.Err(); err != nil {
				http.Error(w, err.Error(), http.StatusInternalServerError)
				return
			}

			// stop tailing when the client disconnects
			select {
			case <-r.Context().Done():
				return
			case <-time.After(1 * time.Second):
			}

			// Reset the scanner to continue reading new lines
			_, err := file.Seek(0, io.SeekCurrent)
			if err != nil {
				http.Error(w, err.Error(), http.StatusInternalServerError)
				return
			}
		}
	})
`
	for _, raced := range []bool{false, true} {
		late := ""
		if raced {
			late = `other.logFile = "z"`
		}
		src := `package handlers
import (
	"bufio"
	"fmt"
	"io"
	"log"
	"net/http"
	"os"
	"time"
)
type TaskNode struct {
	logFile string
	gen     int
}
type DAG struct{ Nodes map[string]*TaskNode }
//lean:system
func Run() {
	port := 8080
	node := &TaskNode{logFile: "a"}
	other := &TaskNode{logFile: "b"}
	other.logFile = "c"
	dag := DAG{Nodes: map[string]*TaskNode{"a": node, "b": other}}
	mux := http.NewServeMux()
` + handler + `
	server := &http.Server{Addr: fmt.Sprintf("localhost:%d", port), Handler: mux}
	log.Printf("UI available on http://%s", server.Addr)
	_ = server.ListenAndServe()
	` + late + `
}`
		res, err := translate.Sources(map[string][]byte{"server.go": []byte(src)}, translate.Options{})
		if err != nil {
			t.Fatal(err)
		}
		checkHTTPSystemLean(t, res.Gen+fmt.Sprintf(`
open Go2Lean.Conc
#eval show IO Unit from do
  let sys := handlers.Run.system
  let (states, edges) := graph sys 4000
  unless edges.isSome do throw (IO.userError "too many states")
  if states.any (fun st => st.panicked) then throw (IO.userError "a panic")
  unless states.any (fun st => cellRaced sys st) == %t do throw (IO.userError "wrong race result")
`, raced))
	}
}

// One goroutine has the reads of all the handlers: a race with the read of any of
// them is there, and the states of the handlers do not multiply.
func TestHTTPManyHandlers(t *testing.T) {
	const n = 5
	var fields, handlers strings.Builder
	for i := range n {
		fmt.Fprintf(&fields, "mu%d sync.Mutex; f%d int; ", i, i)
		fmt.Fprintf(&handlers, `	m.HandleFunc("/h%d", func(w http.ResponseWriter, r *http.Request) {
		for {
			c.mu%d.Lock()
			x := c.f%d
			c.mu%d.Unlock()
			if _, err := fmt.Fprintf(w, "%%d", x); err != nil {
				return
			}
		}
	})
`, i, i, i, i)
	}
	for write := -1; write < n; write++ {
		t.Run(fmt.Sprint(write), func(t *testing.T) {
			t.Parallel()
			after := "c.mu0.Lock(); c.f0 = 1; c.mu0.Unlock()"
			if write >= 0 {
				after = fmt.Sprintf("c.f%d = 1", write)
			}
			checkStates(t, `package handlers
import ("fmt"; "net/http"; "sync")
type cells struct { `+fields.String()+` }
//lean:system
func Run() {
	c := &cells{}
	m := http.NewServeMux()
`+handlers.String()+`	s := &http.Server{Handler: m}
	_ = s.ListenAndServe()
	`+after+`
}`, write >= 0, 1000)
		})
	}
}
