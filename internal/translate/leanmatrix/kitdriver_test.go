package leanmatrix

import (
	"fmt"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// A short copy of StartServer of Kit, with a function that starts it as Kit does
// (issue #1473): one node, one event, one handler.
const kitDriver = `package handlers

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"log"
	"net/http"
	"sync"
)

type TaskNode struct {
	Name   string
	Phase  string
	status sync.RWMutex
}

func (n *TaskNode) MarshalJSON() ([]byte, error) {
	type alias TaskNode
	n.status.RLock()
	defer n.status.RUnlock()
	return json.Marshal((*alias)(n))
}

func (n *TaskNode) setPhase(phase string) {
	n.status.Lock()
	n.Phase = phase
	n.status.Unlock()
}

type DAG[Node any] struct {
	Name  string
	Nodes map[string]Node
}

func StartServer(ctx context.Context, port int, wg *sync.WaitGroup, dag DAG[*TaskNode], events chan *TaskNode) {
	streams := &sync.Map{}
	go func() {
		for event := range events {
			streams.Range(func(key, value any) bool {
				select {
				case value.(chan *TaskNode) <- event:
				default:
				}
				return true
			})
		}
	}()
	mux := http.NewServeMux()
	mux.HandleFunc("/dag", func(w http.ResponseWriter, r *http.Request) {
		marshal, err := json.Marshal(dag)
		if err != nil {
			http.Error(w, err.Error(), http.StatusInternalServerError)
			return
		}
		_, err = w.Write(marshal)
		if err != nil {
			http.Error(w, err.Error(), http.StatusInternalServerError)
		}
	})
	server := &http.Server{Addr: fmt.Sprintf("localhost:%d", port), Handler: mux}
	wg.Add(1)
	go func() {
		defer wg.Done()
		<-ctx.Done()
		if err := server.Shutdown(ctx); err != nil {
			log.Println(err)
		}
	}()
	log.Printf("UI available on http://%s", server.Addr)
	if err := server.ListenAndServe(); err != nil && !errors.Is(err, http.ErrServerClosed) {
		panic(err)
	}
}

//lean:system
func driver() {
	ctx, cancel := context.WithCancel(context.Background())
	node := &TaskNode{Name: "a"}
	dag := DAG[*TaskNode]{Name: "dag", Nodes: map[string]*TaskNode{"a": node}}
	events := make(chan *TaskNode, 1)
	wg := &sync.WaitGroup{}
	go StartServer(ctx, 8080, wg, dag, events)
	node.setPhase("running")
	events <- node
	cancel()
	wg.Wait()
}
`

// The search visits each state of the driver. As in Kit, the Add of the WaitGroup
// can come after the Wait, and the server panics if it cannot listen.
func TestKitDriver(t *testing.T) {
	add := strings.NewReplacer("	wg.Add(1)\n", "", "	go StartServer(", "	wg.Add(1)\n	go StartServer(").Replace(kitDriver)
	quiet := strings.Replace(add, "panic(err)", "log.Println(err)", 1)
	for _, tc := range []struct {
		name, src            string
		race, misuse, panics bool
	}{
		{name: "as in Kit", src: kitDriver, misuse: true, panics: true},
		{name: "Add in the caller", src: add, panics: true},
		{name: "no panic", src: quiet},
		{name: "write with no lock", src: strings.Replace(quiet, "node.setPhase(\"running\")", "node.Phase = \"running\"", 1), race: true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			res, err := translate.Sources(map[string][]byte{"server.go": []byte(tc.src)}, translate.Options{})
			if err != nil {
				t.Fatal(err)
			}
			checkHTTPSystemLean(t, res.Gen+fmt.Sprintf(`
open Go2Lean.Conc
#eval show IO Unit from do
  let sys := handlers.driver.system
  let (states, edges) := graph sys 40000
  unless edges.isSome do throw (IO.userError "too many states")
  unless states.any (mainDone sys) do throw (IO.userError "the program cannot end")
  if states.any (deadlocked sys) then throw (IO.userError "a deadlock")
  unless states.any (cellRaced sys) == %t do throw (IO.userError "wrong race result")
  unless states.any (wgRaced sys) == %t do throw (IO.userError "wrong WaitGroup result")
  unless states.any (fun s => s.panicked) == %t do throw (IO.userError "wrong panic result")
`, tc.race, tc.misuse, tc.panics))
		})
	}
}
