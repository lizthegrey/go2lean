package leanmatrix

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// An error on the first checked write should reach the retry, which can
// succeed or fail. Returning from the handler must skip later writes.
// Inspect the reachable source positions without opening a real listener.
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
	res, err := translate.Sources(map[string][]byte{"handler.go": []byte(src)}, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	var lean strings.Builder
	lean.WriteString(res.Gen)
	lean.WriteString(`
open Go2Lean.Conc
#eval show IO Unit from do
  let sys := handlers.Run.system
  let (states, edges) := graph sys 1000
  unless edges.isSome do throw (IO.userError "too many states")
  let reached := fun (line : String) => states.any fun st => st.procs.any fun p =>
    (sys.funcs.getD p.fid default).pos.getD p.pc "" == line
`)
	for _, name := range []string{"err", "retry", "succeeded", "failed", "firstOK", "unreachable"} {
		before, _, ok := strings.Cut(src, "_, "+name+" :=")
		if !ok {
			t.Fatal(name)
		}
		line := strings.Count(before, "\n") + 1
		fmt.Fprintf(&lean, "  unless reached \"handler.go:%d\" == %t do throw (IO.userError \"wrong reachability for %s\")\n", line, name != "unreachable", name)
	}
	checkHTTPSystemLean(t, lean.String())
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
