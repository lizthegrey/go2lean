package leanmatrix

import (
	"strings"
	"testing"
)

const jsonSource = `package handlers
import ("encoding/json"; "fmt"; "net/http"; "sync")
type task struct { Sh string; Args []string; Ports []port }
type port struct { Host uint16 }
type mark struct { N int; secret int }
func (m mark) MarshalJSON() ([]byte, error) { return json.Marshal(m.N + m.secret) }
type node struct {
	Name  string ` + "`json:\"name\"`" + `
	Task  task   ` + "`json:\"task\"`" + `
	Mark  mark
	hidden string
	Phase string ` + "`json:\"phase,omitempty\"`" + `
	Skip  string ` + "`json:\"-\"`" + `
	Dash  string ` + "`json:\"-,\"`" + `
	gen   int
	mu    sync.RWMutex
	other sync.Mutex
}
METHOD
type graph struct { Name string; Nodes map[string]*node; Children map[string][]string; secret int }
//lean:system
func Run() {
	a := &node{Name: "a"}
	b := &node{Name: "b"}
	loose := &node{Name: "c"}
	dag := GRAPH{Name: "dag", Nodes: map[string]*node{"a": a, "b": b}, Children: map[string][]string{}}
	m := http.NewServeMux()
	m.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
		HANDLER
	})
	s := &http.Server{Handler: m}
	_ = s.ListenAndServe()
	AFTER
	loose.gen = b.gen + dag.secret
	fmt.Println("end")
}`

// json.Marshal of a node or of a graph reads the fields that JSON has, with the
// lock of the MarshalJSON of the node.
func TestHTTPHandlerMarshal(t *testing.T) {
	const (
		locked = `func (n *node) MarshalJSON() ([]byte, error) { type alias node; n.mu.RLock(); defer n.mu.RUnlock(); return json.Marshal((*alias)(n)) }`
		mutex  = `func (n *node) MarshalJSON() ([]byte, error) { type alias node; n.other.Lock(); defer n.other.Unlock(); return json.Marshal((*alias)(n)) }`
		node   = `n := dag.Nodes["a"]; out, err := json.Marshal(n); if err != nil { http.Error(w, err.Error(), 500); return }; fmt.Fprintf(w, "%s", out)`
		graph  = `out, err := json.Marshal(dag); if err != nil { return }; _, err = w.Write(out); if err != nil { http.Error(w, err.Error(), 500) }`
	)
	for _, tc := range []struct {
		name, method, handler, after string
		pointer, raced               bool
	}{
		{name: "field", handler: node, after: `a.Phase = "x"`, raced: true},
		{name: "first field", handler: node, after: `a.Name = "x"`, raced: true},
		{name: "field of a field", handler: node, after: `a.Task.Sh = "x"`, raced: true},
		{name: "slice of a field", handler: node, after: `a.Task.Args = []string{"x"}`, raced: true},
		{name: "slice of structs", handler: node, after: `a.Task.Ports = []port{{1}}`, raced: true},
		{name: "field with the name -", handler: node, after: `a.Dash = "x"`, raced: true},
		{name: "field that JSON does not have", handler: node, after: `a.Skip = "x"; a.gen = 1; a.hidden = "x"`},
		{name: "hidden field that a method of a field gets", handler: node, after: `a.Mark.secret = 1`, raced: true},
		{name: "hidden field that a method of a field gets, with the lock", method: locked, handler: node, after: `a.mu.Lock(); a.Mark.secret = 1; a.mu.Unlock()`},
		{name: "another node of the map", handler: node, after: `b.Name = "x"`, raced: true},
		{name: "node that is not in the map", handler: node, after: `loose.Name = "x"`},
		{name: "no lock of the writer", method: locked, handler: node, after: `a.Phase = "x"`, raced: true},
		{name: "lock", method: locked, handler: node, after: `a.mu.Lock(); a.Phase = "x"; a.mu.Unlock()`},
		{name: "read lock of the writer", method: locked, handler: node, after: `a.mu.RLock(); a.Phase = "x"; a.mu.RUnlock()`, raced: true},
		{name: "another lock", method: locked, handler: node, after: `a.other.Lock(); a.Phase = "x"; a.other.Unlock()`, raced: true},
		{name: "lock of another node", method: locked, handler: node, after: `a.mu.Lock(); b.Phase = "x"; a.mu.Unlock()`, raced: true},
		{name: "mutex", method: mutex, handler: node, after: `a.other.Lock(); a.Phase = "x"; a.other.Unlock()`},
		{name: "mutex that is another", method: mutex, handler: node, after: `a.mu.Lock(); a.Phase = "x"; a.mu.Unlock()`, raced: true},
		{name: "write after the lock", method: locked, handler: node, after: `a.mu.Lock(); a.mu.Unlock(); a.Task.Sh = "x"`, raced: true},
		{name: "graph: node", handler: graph, after: `b.Phase = "x"`, raced: true},
		{name: "graph: node with its lock", method: locked, handler: graph, after: `b.mu.Lock(); b.Phase = "x"; b.mu.Unlock()`},
		{name: "graph: node with no lock", method: locked, handler: graph, after: `b.Phase = "x"`, raced: true},
		{name: "graph: map", handler: graph, after: `dag.Nodes["c"] = loose`, raced: true},
		{name: "graph: other map", handler: graph, after: `dag.Children["a"] = []string{"b"}`, raced: true},
		{name: "graph: other node", handler: graph, after: `loose.Phase = "x"`},
		{name: "pointer to a graph: node", handler: graph, pointer: true, after: `b.Phase = "x"`, raced: true},
		{name: "pointer to a graph: node with its lock", method: locked, handler: graph, pointer: true, after: `b.mu.Lock(); b.Phase = "x"; b.mu.Unlock()`},
		{name: "pointer to a graph: name", handler: graph, pointer: true, after: `dag.Name = "x"`, raced: true},
		{name: "pointer to a graph: map", handler: graph, pointer: true, after: `dag.Children["a"] = []string{"b"}`, raced: true},
		{name: "pointer to a graph: field that JSON does not have", handler: graph, pointer: true, after: `dag.secret = 1`},
		{name: "copy of a graph: field that JSON does not have", handler: graph, after: `dag.secret = 1`, raced: true},
		{name: "address of a graph: node", handler: strings.Replace(graph, "(dag)", "(&dag)", 1), after: `b.Phase = "x"`, raced: true},
		{name: "address of a graph: map", handler: strings.Replace(graph, "(dag)", "(&dag)", 1), after: `dag.Children["a"] = []string{"b"}`, raced: true},
		{name: "address of a graph: other node", handler: strings.Replace(graph, "(dag)", "(&dag)", 1), after: `loose.Phase = "x"`},
		{name: "copy of a graph with a pointer to it: name", handler: graph, after: `p := &dag; p.Name = "x"`, raced: true},
		{name: "copy of a graph with a pointer to it: hidden field", handler: graph, after: `p := &dag; p.secret = 1`, raced: true},
		{name: "copy of a graph with a pointer to it: node", handler: graph, after: `p := &dag; p.secret = b.gen; b.Phase = "x"`, raced: true},
		{name: "captured node", handler: strings.Replace(graph, "(dag)", "(a)", 1), after: `a.Phase = "x"`, raced: true},
		{name: "captured node, another one", handler: strings.Replace(graph, "(dag)", "(a)", 1), after: `b.Phase = "x"`},
		{name: "captured node with its lock", method: locked, handler: strings.Replace(graph, "(dag)", "(a)", 1), after: `a.mu.Lock(); a.Phase = "x"; a.mu.Unlock()`},
		{name: "no variable for the bytes", handler: `n := dag.Nodes["a"]; _, err := json.Marshal(n); if err != nil { return }; fmt.Fprintf(w, "x")`, after: `a.Phase = "x"`, raced: true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			ty := "graph"
			if tc.pointer {
				ty = "&graph"
			}
			checkStream(t, strings.NewReplacer("METHOD", tc.method, "GRAPH", ty, "HANDLER", tc.handler, "AFTER", tc.after).Replace(jsonSource), tc.raced)
		})
	}
}

// The handlers /dag and /events of Kit, word for word, with a smaller task.
func TestHTTPKitMarshal(t *testing.T) {
	const src = `package handlers
import ("encoding/json"; "fmt"; "math/rand"; "net/http"; "sync")
type Strings []string
type Port struct { ContainerPort, HostPort uint16 }
func (p Port) GetHostPort() uint16 { if p.HostPort == 0 { return p.ContainerPort }; return p.HostPort }
func (p Port) String() string {
	if p.GetHostPort() == p.ContainerPort {
		return fmt.Sprint(p.ContainerPort)
	}
	return fmt.Sprintf("%d:%d", p.ContainerPort, p.GetHostPort())
}
type Ports []Port
func (p Ports) MarshalJSON() ([]byte, error) {
	var x Strings
	for _, port := range p {
		x = append(x, port.String())
	}
	return json.Marshal(x)
}
type Probe struct { Path string }
type Task struct {
	Sh string ` + "`json:\"sh,omitempty\"`" + `
	LivenessProbe *Probe ` + "`json:\"livenessProbe,omitempty\"`" + `
	Args Strings
	Ports Ports ` + "`json:\"ports,omitempty\"`" + `
}
type TaskNode struct {
	Name string ` + "`json:\"name\"`" + `
	Task Task ` + "`json:\"task\"`" + `
	logFile string
	Phase string ` + "`json:\"phase\"`" + `
	gen int
	status sync.RWMutex
}
func (n *TaskNode) MarshalJSON() ([]byte, error) {
	type alias TaskNode
	n.status.RLock()
	defer n.status.RUnlock()
	return json.Marshal((*alias)(n))
}
type DAG struct {
	Name string ` + "`json:\"name\"`" + `
	Nodes map[string]*TaskNode ` + "`json:\"nodes\"`" + `
	Children map[string][]string ` + "`json:\"children\"`" + `
}
//lean:system
func Run() {
	node := &TaskNode{Name: "a"}
	dag := DAG{Nodes: map[string]*TaskNode{"a": node}, Children: map[string][]string{}}
	streams := &sync.Map{}
	go func() {
		WRITE
		event := node
		streams.Range(func(key, value any) bool {
			select {
			case value.(chan *TaskNode) <- event:
			default:
			}
			return true
		})
	}()
	mux := http.NewServeMux()
	mux.HandleFunc("/dag", func(w http.ResponseWriter, r *http.Request) {
		// return the dag
		marshal, err := json.Marshal(dag)
		if err != nil {
			http.Error(w, err.Error(), http.StatusInternalServerError)
			return
		}
		w.Header().Set("Content-Type", "application/json")
		_, err = w.Write(marshal)
		if err != nil {
			http.Error(w, err.Error(), http.StatusInternalServerError)
		}
	})
	mux.HandleFunc("/events", func(w http.ResponseWriter, r *http.Request) {

		id := rand.Int()

		// create a stream for this connection
		stream := make(chan *TaskNode, 100)

		// load the stream with the current state
		for _, node := range dag.Nodes {
			stream <- node
		}
		streams.Store(id, stream)
		defer func() {
			streams.Delete(id)
		}()

		// return an event stream
		w.Header().Set("Content-Type", "text/event-stream")
		for {
			select {
			case <-r.Context().Done():
				return
			case event := <-stream:
				marshal, err := json.Marshal(event)
				if err != nil {
					http.Error(w, err.Error(), http.StatusInternalServerError)
					return
				}
				_, err = fmt.Fprintf(w, "data: %s\n\n", marshal)
				if err != nil {
					return
				}
				w.(http.Flusher).Flush()
			}
		}
	})
	server := &http.Server{Handler: mux}
	_ = server.ListenAndServe()
}`
	for _, tc := range []struct {
		name, write string
		raced       bool
	}{
		{name: "with the lock", write: `node.status.Lock(); node.Phase = "running"; node.status.Unlock()`},
		{name: "with no lock", write: `node.Phase = "running"`, raced: true},
		{name: "ports with the lock", write: `node.status.Lock(); node.Task.Ports = Ports{{80, 0}}; node.status.Unlock()`},
		{name: "ports with no lock", write: `node.Task.Ports = Ports{{80, 0}}`, raced: true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			checkStates(t, strings.Replace(src, "WRITE", tc.write, 1), tc.raced, 40000)
		})
	}
}
