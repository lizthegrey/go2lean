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
		{"format method", "fmt.Fprintf(w, \"%s\", text(\"x\"))"},
	}
	// Check the cases in one package so net/http need only be loaded once.
	var src strings.Builder
	src.WriteString(`package handlers
import "net/http"
import "fmt"
var other http.ResponseWriter
var status int
type text string
func (t text) String() string { status++; return "x" }
func message() string { status++; return "x" }
//lean:system
func Run() {
	counter := 0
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
