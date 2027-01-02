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

const systemWithLogger = `//lean:system
func Serve() { log.Println("hello") }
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
		{"random reader", `"crypto/rand"`, "rand.Reader = nil", "crypto/rand.Reader"},
		{"address of the random reader", `r "crypto/rand"`, "p := &r.Reader; *p = nil", "crypto/rand.Reader"},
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
		{"random reader", httpSource, `import "crypto/rand"
func init() { rand.Reader = nil }`, "a file of the module that changes crypto/rand.Reader"},
		{"dot import logger", httpSource, `import . "log"
func init() { SetOutput(nil) }`, "a file of the module that refers to log.SetOutput"},
		{"logger without server", "package app\nimport \"log\"\n" + systemWithLogger, `import "log"
func init() { log.SetOutput(nil) }`, "a file of the module that refers to log.SetOutput"},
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

func TestConcurrentLoggerRejectsCallbacks(t *testing.T) {
	for _, tc := range []struct{ name, declarations, statement, want string }{
		{"replaced writer", `
type writer struct{}
func (writer) Write(p []byte) (int, error) { panic("writer") }
func init() { log.SetOutput(writer{}) }
`, `log.Println("hello")`, "a use of log.SetOutput"},
		{"format method on constant", `
type number int
func (number) String() string { panic("string") }
`, `log.Printf("%v", number(1))`, "of a function of log"},
		{"nested method", `
type number int
func (number) GoString() string { panic("go string") }
`, `log.Printf("%#v", [1]number{1})`, "of a function of log"},
		{"array", "", `log.Print([1]int{1})`, "of a function of log"},
		{"variadic expansion", "", `log.Print([]any{1}...)`, "with a slice of arguments"},
		{"deferred variadic expansion", "", `defer log.Print(nil...)`, "with a slice of arguments"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := "package p\nimport \"log\"\n" + tc.declarations +
				"\n//lean:system\nfunc Run() { " + tc.statement + " }\n"
			_, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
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
		{"replaced random reader", "os.Stdout", "rand.Reader = nil", "crypto/rand.Reader"},
		{"replaced standard file", "os.Stdout", "os.Stdout = &os.File{}", "os.Stdout"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			root := writeFiles(t, map[string]string{
				"go.mod":        "module example.com/http-app\n\ngo 1.24\n\nrequire example.com/logger v0.0.0\nreplace example.com/logger => ./logger\n",
				"app.go":        "package app\nimport (\"net/http\"; _ \"example.com/logger\")\n" + httpSystemWithFreshServer,
				"logger/go.mod": "module example.com/logger\n\ngo 1.24\n",
				"logger/logger.go": "package logger\nimport (\"crypto/rand\"; \"log\"; \"os\")\nvar _ = rand.Reader\nfunc init() {\n" +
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

// TestHTTPSystemHookInOtherModule uses a hook in a package of another module that
// the server does not import (issue #1477). It counts if one program can have both.
func TestHTTPSystemHookInOtherModule(t *testing.T) {
	const evil = `package evil
import "log"
type writer struct{}
func (writer) Write([]byte) (int, error) { panic("writer") }
func init() { log.SetOutput(writer{}) }
`
	const blank = "package mid\nimport _ \"example.com/evil\"\n"
	const mainBoth = "package main\nimport (\n_ \"example.com/m/app\"\n_ \"example.com/mid\"\n)\nfunc main() {}\n"
	for _, tc := range []struct {
		name, evil, mid, midTagged, main, tool, want string
	}{
		{"only main imports it", evil, blank, "", mainBoth, "", "log.SetOutput"},
		{"logger without server", evil, blank, "", mainBoth, "", "log.SetOutput"},
		{"slog", "package evil\nimport \"log/slog\"\nfunc Set(l *slog.Logger) { slog.SetDefault(l) }\n", blank, "", mainBoth, "", "log/slog.SetDefault"},
		{"resolver", "package evil\nimport \"net\"\nfunc init() { net.DefaultResolver = nil }\n", blank, "", mainBoth, "", "net.DefaultResolver"},
		{"default logger", "package evil\nimport \"log\"\nfunc L() *log.Logger { return log.Default() }\n", blank, "", mainBoth, "", "log.Default"},
		{"behind a build tag", evil, "package mid\n", "//go:build special\n\n" + blank, mainBoth, "", "log.SetOutput"},
		{"standard file", "package evil\nimport (\n\"log\"\n\"os\"\n)\nfunc init() { log.SetOutput(os.Stdout) }\n", blank, "", mainBoth, "", ""},
		{"another program", evil, blank, "", "package main\nimport _ \"example.com/m/app\"\nfunc main() {}\n", "package main\nimport _ \"example.com/mid\"\nfunc main() {}\n", ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			files := map[string]string{
				"go.mod": "module example.com/m\n\ngo 1.24\n\nrequire (\nexample.com/mid v0.0.0\nexample.com/evil v0.0.0\n)\n" +
					"replace example.com/mid => ./mid\nreplace example.com/evil => ./evil\n",
				"app/server.go": "package app\nimport \"net/http\"\n" + httpSystemWithFreshServer,
				"cmd/main.go":   tc.main,
				"mid/go.mod":    "module example.com/mid\n\ngo 1.24\n\nrequire example.com/evil v0.0.0\n",
				"mid/mid.go":    tc.mid,
				"evil/go.mod":   "module example.com/evil\n\ngo 1.24\n",
				"evil/evil.go":  tc.evil,
			}
			if tc.name == "logger without server" {
				files["app/server.go"] = "package app\nimport \"log\"\n" + systemWithLogger
			}
			if tc.midTagged != "" {
				files["mid/tagged.go"] = tc.midTagged
			}
			if tc.tool != "" {
				files["tool/main.go"] = tc.tool
			}
			_, err := Dir(filepath.Join(writeFiles(t, files), "app"), Options{})
			if tc.want == "" {
				if err != nil {
					t.Fatalf("translate: %v", err)
				}
			} else if want := "the package example.com/evil, which can be in one program with it and which refers to " + tc.want; err == nil || !strings.Contains(err.Error(), want) {
				t.Fatalf("translate = %v, want %q", err, want)
			}
		})
	}
}

// The writers of log.New are variables, which a program can assign.
func TestNewLoggerRejectsAnotherWriter(t *testing.T) {
	for _, tc := range []struct{ name, declarations, want string }{
		{"no change", "", ""},
		{"os.Stdout", "func init() { os.Stdout = nil }", "a use of os.Stdout"},
		{"io.Discard", "func init() { io.Discard = nil }", "a use of io.Discard"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := "package p\nimport (\n\"io\"\n\"log\"\n\"os\"\n)\n" + tc.declarations +
				"\n//lean:system\nfunc Run() {\nl := log.New(os.Stdout, \"\", 0)\nl.Print(\"x\")\nlog.New(io.Discard, \"\", 0).Print(\"x\")\n}\n"
			_, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
			if tc.want == "" && err != nil || tc.want != "" && (err == nil || !strings.Contains(err.Error(), tc.want)) {
				t.Fatalf("translate = %v, want %q", err, tc.want)
			}
		})
	}
}
