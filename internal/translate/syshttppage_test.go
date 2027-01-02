package translate

import (
	"strings"
	"testing"
)

// A handler can write an embedded file, if no code can change the variable.
func TestHTTPEmbeddedPage(t *testing.T) {
	const src = `package handlers
import (_ "embed"; "fmt"; "net/http"; "os")
//go:embed index.html
VAR
DECL
func use(p *string) { *p = "x" }
//lean:system
func Run() {
	PROGRAM
	m := http.NewServeMux()
	m.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
		// if internal/index.html exists, serve that
		_, err := os.Stat("internal/index.html")
		if err == nil {
			http.ServeFile(w, r, "internal/index.html")
			return
		}
		w.Header().Set("Content-Type", "text/html")
		WRITE
		if err != nil {
			http.Error(w, err.Error(), http.StatusInternalServerError)
		}
	})
	s := &http.Server{Handler: m}
	_ = s.ListenAndServe()
	fmt.Println("end")
}`
	const write = `_, err = w.Write([]byte(page))`
	for _, tc := range []struct {
		name, decl, vars, program, write string
		ok                               bool
	}{
		{name: "Kit", ok: true},
		{name: "two writes", write: write + "; _, err = w.Write([]byte((page)))", ok: true},
		{name: "exported", vars: "var Page string", write: `_, err = w.Write([]byte(Page))`},
		{name: "bytes", vars: "var page []byte"},
		{name: "bytes that the handler writes", vars: "var page []byte", write: `_, err = w.Write(page)`},
		{name: "named type", vars: "type text string; var page text"},
		{name: "no file", vars: "var _ string; var page string"},
		{name: "assignment", program: `page = "x"`},
		{name: "assignment in a goroutine", program: `go func() { page = "x" }()`},
		{name: "assignment in a handler", write: `page = "x"; ` + write},
		{name: "address", program: `use(&page)`},
		{name: "address in another function", decl: `func Set() *string { return &page }`},
		{name: "assignment in another function", decl: `func Set(s string) { page = s }`},
		{name: "assignment in init", decl: `func init() { page = "x" }`},
		{name: "assignment in a trusted function", decl: "//lean:trusted\nfunc Set(s string) { page = s }"},
		{name: "address in a variable", decl: `var other = &page`},
		{name: "read in the program", program: `fmt.Println(page)`},
		{name: "read in another function", decl: "//lean:ensures len(b) >= 0\nfunc Get() (b []byte) { return []byte(page) }"},
		{name: "part", write: `_, err = w.Write([]byte(page[1:]))`},
		{name: "byte", write: `_, err = w.Write([]byte{page[0]})`},
		{name: "argument of Fprintf", write: `_, err = fmt.Fprintf(w, "%s", page)`},
		{name: "bytes in a variable", write: `b := []byte(page); b[0] = 1; _, err = w.Write(b)`},
		{name: "runes", write: `_, err = w.Write([]byte(string([]rune(page))))`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			vars, w := tc.vars, tc.write
			if vars == "" {
				vars = "var page string"
			}
			if w == "" {
				w = write
			}
			text := strings.NewReplacer("VAR", vars, "DECL", tc.decl, "PROGRAM", tc.program, "WRITE", w).Replace(src)
			res, err := Sources(map[string][]byte{"handler.go": []byte(text)}, Options{})
			if tc.ok && err == nil {
				// The model is that of a constant text.
				same, err := Sources(map[string][]byte{"handler.go": []byte(strings.NewReplacer("[]byte(page)", `[]byte("x")`, "[]byte((page))", `[]byte("x")`).Replace(text))}, Options{})
				if err != nil {
					t.Fatal(err)
				}
				if same.Gen != res.Gen {
					t.Errorf("another model:\n%s\n%s", res.Gen, same.Gen)
				}
			}
			if tc.ok != (err == nil) || err != nil && !strings.Contains(err.Error(), "unsupported") {
				t.Errorf("error: %v", err)
			}
		})
	}
}
