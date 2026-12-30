package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

const httpSystemWithFreshServer = `//lean:system
func Serve() {
	mux := http.NewServeMux()
	server := &http.Server{Handler: mux}
	_ = server.ListenAndServe()
}
`

func TestHTTPSystemRejectsAmbientCallbacks(t *testing.T) {
	tests := []struct {
		name, imports, setup, want string
	}{
		{"logger", `"log"`, "log.SetOutput(nil)", "log.SetOutput"},
		{"zero file", `"log"; "os"`, "log.SetOutput(&os.File{})", "log.SetOutput"},
		{"replaced output", `"os"`, "os.Stdout = &os.File{}", "os.Stdout"},
		{"overwritten error stream", `. "os"`, "*Stderr = File{}", "os.Stderr"},
		{"default logger", `logger "log"`, "_ = logger.Default()", "log.Default"},
		{"structured logger", `"log/slog"`, "slog.SetDefault(nil)", "log/slog.SetDefault"},
		{"resolver", `"net"`, "net.DefaultResolver.Dial = nil", "net.DefaultResolver"},
		{"body reader", `"io"`, "io.Discard = nil", "io.Discard"},
		{"write error", "", "http.ErrContentLength = nil", "net/http.ErrContentLength"},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			src := "package p\nimport \"net/http\"\n"
			if tc.imports != "" {
				src += "import (" + tc.imports + ")\n"
			}
			src += "func init() { " + tc.setup + " }\n" + httpSystemWithFreshServer
			_, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
			if err == nil || !strings.Contains(err.Error(), "a use of "+tc.want+" that can install a callback") {
				t.Fatalf("translate = %v, want rejection of %s", err, tc.want)
			}
		})
	}
}

func TestHTTPSystemRejectsAmbientChangesInImporter(t *testing.T) {
	httpSource := "package app\nimport \"net/http\"\n" + httpSystemWithFreshServer
	for _, tc := range []struct{ name, source, importer, want string }{
		{"escaped HTTP import", httpSource, `import h "net\x2fhttp"
func init() { h.ErrServerClosed = nil }`, "a file of the module that changes net/http.ErrServerClosed"},
		{"dot import logger", httpSource, `import . "log"
func init() { SetOutput(nil) }`, "a file of the module that refers to log.SetOutput"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			root := writeFiles(t, map[string]string{
				"go.mod":        "module example.com/http-system\n\ngo 1.24\n",
				"app/server.go": tc.source,
				"main/main.go":  "package main\nimport _ \"example.com/http-system/app\"\n" + tc.importer + "\nfunc main() {}\n",
			})
			_, err := Dir(filepath.Join(root, "app"), Options{})
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("translate = %v, want %q", err, tc.want)
			}
		})
	}
}

func TestHTTPSystemRejectsTerminationContract(t *testing.T) {
	src := "package p\nimport \"net/http\"\n//lean:terminates\n" + httpSystemWithFreshServer
	_, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
	if err == nil || !strings.Contains(err.Error(), "//lean:terminates on a system with an HTTP server") {
		t.Fatalf("translate = %v, want rejection of termination contract", err)
	}
}

func TestHTTPSystemLoggerFileInImporter(t *testing.T) {
	for _, tc := range []struct{ name, declaration, update, want string }{
		{"standard file", "", "log.SetOutput(os.Stdout)", ""},
		{"shadowed package", `type writer struct{}
func (writer) Write(p []byte) (int, error) { return len(p), nil }`,
			"_ = os.Stdout; os := struct{ Stdout writer }{}; log.SetOutput(os.Stdout)",
			"a file of the module that refers to log.SetOutput"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			root := writeFiles(t, map[string]string{
				"go.mod":        "module example.com/http-logger\n\ngo 1.24\n",
				"app/server.go": "package app\nimport \"net/http\"\n" + httpSystemWithFreshServer,
				"main/main.go":  "package main\nimport (\"log\"; \"os\"; _ \"example.com/http-logger/app\")\n" + tc.declaration + "\nfunc main() { " + tc.update + " }\n",
			})
			_, err := Dir(filepath.Join(root, "app"), Options{})
			if tc.want == "" && err != nil || tc.want != "" && (err == nil || !strings.Contains(err.Error(), tc.want)) {
				t.Fatalf("translate = %v, want %q", err, tc.want)
			}
		})
	}
}

func TestHTTPSystemRejectsLogHookWithLineDirective(t *testing.T) {
	root := writeFiles(t, map[string]string{
		"go.mod":        "module example.com/http-logger\n\ngo 1.24\n",
		"app/server.go": "package app\nimport \"net/http\"\n" + httpSystemWithFreshServer,
		"main/source.go": `package main
import "example.com/http-logger/app"
func main() { app.Serve() }
`,
		"main/setup.go": `//line source.go:1
package main
import "log"
type writer struct{}
func (writer) Write(p []byte) (int, error) { return len(p), nil }
func init() { log.SetOutput(writer{}) }
`,
	})
	_, err := Dir(filepath.Join(root, "app"), Options{})
	if err == nil || !strings.Contains(err.Error(), "a file of the module that refers to log.SetOutput") {
		t.Fatalf("translate = %v, want rejection of the log hook in setup.go", err)
	}
}

func TestHTTPLoggerOutputFromAnotherModule(t *testing.T) {
	for _, tc := range []struct {
		name, output, change, want string
	}{
		{"zero file", "&os.File{}", "", "log.SetOutput"},
		{"aliased file", "out", "out := &os.File{}", "log.SetOutput"},
		{"lookalike field", "file.Stdout", "file := struct{ Stdout *os.File }{&os.File{}}", "log.SetOutput"},
		{"standard file", "os.Stdout", "", ""},
		{"replaced standard file", "os.Stdout", "os.Stdout = &os.File{}", "os.Stdout"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			root := writeFiles(t, map[string]string{
				"go.mod":        "module example.com/http-app\n\ngo 1.24\n\nrequire example.com/logger v0.0.0\nreplace example.com/logger => ./logger\n",
				"app.go":        "package app\nimport (\"net/http\"; _ \"example.com/logger\")\n" + httpSystemWithFreshServer,
				"logger/go.mod": "module example.com/logger\n\ngo 1.24\n",
				"logger/logger.go": "package logger\nimport (\"log\"; \"os\")\nfunc init() {\n" +
					tc.change + "\nlog.SetOutput(" + tc.output + ")\n}\n",
			})
			_, err := Dir(root, Options{})
			if tc.want == "" {
				if err != nil {
					t.Fatalf("translate: %v", err)
				}
			} else if err == nil || !strings.Contains(err.Error(), "the package example.com/logger, which refers to "+tc.want) {
				t.Fatalf("translate = %v, want an error for %s in the dependency", err, tc.want)
			}
		})
	}
}

func TestHTTPSystemRejectsStandardFileOverwriteInImporter(t *testing.T) {
	root := writeFiles(t, map[string]string{
		"go.mod":        "module example.com/http-logger\n\ngo 1.24\n",
		"app/server.go": "package app\nimport \"net/http\"\n" + httpSystemWithFreshServer,
		"main/main.go": `package main
import (
	"os"
	"example.com/http-logger/app"
)
func main() {
	*os.Stderr = os.File{}
	app.Serve()
}
`,
	})
	_, err := Dir(filepath.Join(root, "app"), Options{})
	if err == nil || !strings.Contains(err.Error(), "a file of the module that changes os.Stderr") {
		t.Fatalf("translate = %v, want rejection of the standard-file overwrite in the importer", err)
	}
}
