package leanmatrix

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// The model accepts both outcomes of each write, and has no step of the handler.
func TestHTTPHandlerWrites(t *testing.T) {
	const src = `package handlers
import (
	"fmt"
	web "net/http"
)
//lean:system
func Run() {
	m := web.NewServeMux()
	m.HandleFunc("/dag", func(w web.ResponseWriter, r *web.Request) {
		w.Header().Set("Content-Type", "application/json")
		_, _ = w.Write([]byte("first"))
		fmt.Fprintf(w, "%s", "next")
		_, err := w.Write([]byte("x"))
		if err != nil {
			web.Error(w, err.Error(), web.StatusInternalServerError)
			_, retry := fmt.Fprintf(w, "%s", "retry")
			if retry == nil {
				_, succeeded := w.Write([]byte("ok"))
				if succeeded != nil { return }
			} else {
				web.Error(w, retry.Error(), 500)
				_, failed := w.Write([]byte("fail"))
				if failed != nil { return }
			}
			return
		}
		if err != nil {
			_, unreachable := w.Write([]byte("unreachable"))
			if unreachable != nil { return }
		}
		_, firstOK := w.Write([]byte("done"))
		if firstOK != nil { web.Error(w, "error", web.StatusBadGateway) }
	})
	s := &web.Server{Handler: m}
	_ = s.ListenAndServe()
}`
	checkNoSteps(t, src)
}

// A flush neither panics nor ends the handler, and needs no step.
func TestHTTPHandlerFlush(t *testing.T) {
	const src = `package handlers
import (
	"fmt"
	web "net/http"
)
//lean:system
func Run() {
	m := web.NewServeMux()
	m.HandleFunc("/events", func(w web.ResponseWriter, r *web.Request) {
		w.(web.Flusher).Flush()
		w.Header().Set("Content-Type", "text/event-stream")
		_, err := fmt.Fprintf(w, "%s", "data")
		if err != nil {
			web.Error(w, err.Error(), 500)
			((w).(web.Flusher)).Flush()
			_, failed := w.Write([]byte("x"))
			if failed != nil { return }
			return
		}
		w.(web.Flusher).Flush()
		_, again := w.Write([]byte("x"))
		if again != nil {
			_, lost := w.Write([]byte("x"))
			if lost != nil { return }
		} else {
			_, kept := w.Write([]byte("x"))
			if kept != nil { return }
		}
	})
	s := &web.Server{Handler: m}
	_ = s.ListenAndServe()
}`
	checkNoSteps(t, src)
}

// The handler of / in Kit, which uses the variable of one error for another.
func TestHTTPHandlerReusedError(t *testing.T) {
	const src = `package handlers
import (
	"net/http"
	"os"
)
//lean:system
func Run() {
	m := http.NewServeMux()
	m.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
		_, err := os.Stat("index.html")
		if err == nil {
			http.ServeFile(w, r, "index.html")
			_, served := w.Write([]byte("x"))
			if served != nil { return }
			return
		}
		if err == nil {
			_, stale := w.Write([]byte("x"))
			if stale != nil { return }
		}
		_, err = w.Write([]byte("page"))
		if err != nil {
			http.Error(w, err.Error(), 500)
			_, failed := w.Write([]byte("x"))
			if failed != nil { return }
			return
		}
		_, wrote := w.Write([]byte("x"))
		if wrote != nil { return }
		if err != nil {
			_, old := w.Write([]byte("x"))
			if old != nil { return }
		}
	})
	s := &http.Server{Handler: m}
	_ = s.ListenAndServe()
}`
	checkNoSteps(t, src)
}

// The control flow of the streaming handlers of Kit, also a handler that never
// ends. The server can still shut down.
func TestHTTPHandlerLoops(t *testing.T) {
	const src = `package handlers
import (
	"context"
	"fmt"
	"net/http"
	"time"
)
//lean:system
func Run() {
	m := http.NewServeMux()
	m.HandleFunc("/logs/{task}", func(w http.ResponseWriter, r *http.Request) {
		task := r.PathValue("task")
		_, err := fmt.Fprintf(w, "%s", task)
		for {
			_, inner := w.Write([]byte(task))
			if inner != nil {
				http.Error(w, task, 500)
				break
			}
			select {
			case <-r.Context().Done():
				_, gone := w.Write([]byte("x"))
				if gone != nil { return }
				return
			case <-time.After(1 * time.Second):
				if err != nil { break }
				_, tick := w.Write([]byte("x"))
				if tick != nil { continue }
			}
			_, after := w.Write([]byte("x"))
			if after != nil { continue }
			if err == nil {
				_, err = w.Write([]byte("x"))
				if err != nil {
					_, again := w.Write([]byte("x"))
					if again != nil { return }
				}
			}
		}
		_, ended := w.Write([]byte("x"))
		if ended != nil { return }
		if err != nil {
			_, kept := w.Write([]byte("x"))
			if kept != nil { return }
		}
		select {
		case <-r.Context().Done():
			return
		default:
		}
		<-r.Context().Done()
		for {
			return
		}
	})
	m.HandleFunc("/spin", func(w http.ResponseWriter, r *http.Request) {
		for {
			for {
				break
			}
			_, nested := w.Write([]byte("x"))
			if nested != nil { continue }
			select {
			case <-r.Context().Done():
				break
			case <-time.After(1):
				for {
				}
			}
		}
		_, never := w.Write([]byte("x"))
		if never != nil { return }
	})
	s := &http.Server{Handler: m}
	go func() {
		_ = s.Shutdown(context.Background())
	}()
	_ = s.ListenAndServe()
}`
	checkNoSteps(t, src)
}

// The handler of /logs/{task} in Kit, with a constant path.
func TestHTTPHandlerReadsFile(t *testing.T) {
	const src = `package handlers
import (
	"bufio"
	"fmt"
	"io"
	"net/http"
	"os"
	"time"
)
//lean:system
func Run() {
	m := http.NewServeMux()
	m.HandleFunc("/logs", func(w http.ResponseWriter, r *http.Request) {
		file, err := os.Open("task.log")
		if err != nil {
			http.Error(w, err.Error(), 500)
			_, missing := w.Write([]byte("x"))
			if missing != nil { return }
			return
		}
		defer file.Close()
		for {
			scanner := bufio.NewScanner(file)
			for scanner.Scan() {
				line := scanner.Text()
				_, err := fmt.Fprintf(w, "data: %s", line)
				if err != nil {
					http.Error(w, err.Error(), 500)
					return
				}
				w.(http.Flusher).Flush()
				if _, inside := w.Write([]byte(line)); inside != nil { return }
			}
			_, scanned := w.Write([]byte("x"))
			if scanned != nil { return }
			if err := scanner.Err(); err != nil {
				http.Error(w, err.Error(), 500)
				_, failed := w.Write([]byte("x"))
				if failed != nil { return }
				return
			}
			if err != nil {
				_, stale := w.Write([]byte("x"))
				if stale != nil { return }
			}
			select {
			case <-r.Context().Done():
				return
			case <-time.After(1 * time.Second):
			}
			_, err := file.Seek(0, io.SeekCurrent)
			if err != nil {
				http.Error(w, err.Error(), 500)
				_, sought := w.Write([]byte("x"))
				if sought != nil { return }
				return
			}
		}
	})
	m.HandleFunc("/first", func(w http.ResponseWriter, r *http.Request) {
		file, _ := os.Open("task.log")
		scanner := bufio.NewScanner(file)
		for scanner.Scan() {
			break
		}
		_, first := w.Write([]byte("x"))
		if first != nil { return }
		file.Close()
	})
	m.HandleFunc("/two", func(w http.ResponseWriter, r *http.Request) {
		_, err := os.Stat("task.log")
		if err != nil { return }
		file, err := os.Open("task.log")
		if err != nil {
			_, reopened := w.Write([]byte("x"))
			if reopened != nil { return }
		}
		file.Close()
	})
	m.HandleFunc("/wait", func(w http.ResponseWriter, r *http.Request) {
		for {
			select {
			case <-r.Context().Done():
				return
			case <-time.After(1):
				continue
			}
			_, skipped := w.Write([]byte("x"))
			if skipped != nil { return }
		}
	})
	s := &http.Server{Handler: m}
	_ = s.ListenAndServe()
}`
	checkNoSteps(t, src)
}

func TestHTTPBindBeforeBaseContext(t *testing.T) {
	const src = `package handlers
import (
	"context"
	"net"
	"net/http"
)
//lean:system
func BindBeforeBase() {
	var base context.Context
	m := http.NewServeMux()
	s := &http.Server{
		Addr: "localhost:-1",
		Handler: m,
		BaseContext: func(net.Listener) context.Context { return base },
	}
	_ = s.ListenAndServe()
}`
	res, err := translate.Sources(map[string][]byte{"server.go": []byte(src)}, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	// Go returns on bind failure before invoking BaseContext. If the
	// model dropped that transition, the nil callback would always panic.
	checkHTTPSystemLean(t, res.Gen+`
open Go2Lean.Conc
#eval show IO Unit from do
  let sys := handlers.BindBeforeBase.system
  let (states, edges) := graph sys 1000
  unless edges.isSome do throw (IO.userError "too many states")
  unless states.any (fun st => mainDone sys st && !st.panicked) do
    throw (IO.userError "bind failure must return before BaseContext")
`)
}

// checkNoSteps checks that the model of the program has no instruction of the body
// of a handler, and that the server can end.
func checkNoSteps(t *testing.T, src string) {
	t.Helper()
	res, err := translate.Sources(map[string][]byte{"handler.go": []byte(src)}, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, "handler.go", src, 0)
	if err != nil {
		t.Fatal(err)
	}
	handlers := 0
	ast.Inspect(f, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		if !ok || len(c.Args) != 2 {
			return true
		}
		lit, ok := c.Args[1].(*ast.FuncLit)
		if !ok {
			return true
		}
		handlers++
		for line := fset.Position(lit.Body.Lbrace).Line + 1; line < fset.Position(lit.Body.Rbrace).Line; line++ {
			if strings.Contains(res.Gen, fmt.Sprintf(`"handler.go:%d"`, line)) {
				t.Errorf("the model has an instruction of line %d of a handler", line)
			}
		}
		return true
	})
	if handlers == 0 {
		t.Fatal("no handler")
	}
	checkHTTPSystemLean(t, res.Gen+`
open Go2Lean.Conc
#eval show IO Unit from do
  let sys := handlers.Run.system
  let (states, edges) := graph sys 400
  unless edges.isSome do throw (IO.userError "too many states")
  if states.any (fun st => st.panicked || raced sys st) then throw (IO.userError "a bad state")
  unless states.any (mainDone sys) do throw (IO.userError "the server cannot end")
`)
}

func checkHTTPSystemLean(t *testing.T, lean string) {
	t.Helper()
	if testing.Short() {
		return
	}
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	file := filepath.Join(t.TempDir(), "handler.lean")
	if err := os.WriteFile(file, []byte(lean), 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("lake", "env", "lean", file)
	cmd.Dir = "../../.."
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("Lean reachability: %v\n%s\n%s", err, out, lean)
	}
}

func TestHTTPServerAddress(t *testing.T) {
	src, err := os.ReadFile(filepath.Join("..", "testdata", "syshttpaddr", "input.go"))
	if err != nil {
		t.Fatal(err)
	}
	res, err := translate.Sources(map[string][]byte{"input.go": src}, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	checkHTTPSystemLean(t, res.Gen+`
open Go2Lean.Conc
#eval show IO Unit from do
  for sys in [p.ReadServerAddress.system, p.ReadDefaultAddress.system] do
    let (states, edges) := graph sys 1000
    unless edges.isSome do throw (IO.userError "too many states")
    unless states.any (mainDone sys) do throw (IO.userError "no completed read")
    if states.any (fun st => st.panicked || deadlocked sys st || cellRaced sys st) then
      throw (IO.userError "an address read reached a bad state")
`)
}
