package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

func TestHTTPUnusedLoggerInstaller(t *testing.T) {
	const installer = `package dep
import "log"
func InstallWriter() { log.SetOutput(nil) }
`
	const calls = `package app
import "example.com/dep"
var use = dep.InstallWriter
`
	for _, tc := range []struct {
		name, file, content string
		before, cgo         string
		reject              bool
	}{
		{name: "unused direct dependency"},
		{name: "unused sibling dependency", before: "sibling"},
		{name: "Cgo enabled", file: "dep/foreign.go", cgo: "1", content: "//go:build special\n\npackage dep\nimport \"C\"\n", reject: true},
		{name: "Cgo disabled", file: "dep/foreign.go", cgo: "0", content: "//go:build special\n\npackage dep\nimport \"C\"\n"},
		{name: "unrelated assembly", file: "dep/extra_arm64.s", content: "#include \"textflag.h\"\n"},
		{name: "function value", file: "app/use.go", content: calls, reject: true},
		{name: "other build tag", file: "app/use.go", content: "//go:build special\n\n" + calls, reject: true},
		{name: "same package initializer", file: "dep/use.go", content: "package dep\nfunc init() { InstallWriter() }\n", reject: true},
		{name: "dot import", file: "app/use.go", content: "package app\nimport . \"example.com/dep\"\nvar use = InstallWriter\n", reject: true},
		{name: "reflection method", file: "app/use.go", content: "package app\nimport \"example.com/dep\"\ntype runner struct{}\nfunc (runner) Run() { dep.InstallWriter() }\n", reject: true},
		{name: "second hook", file: "dep/use.go", content: "package dep\nimport \"log\"\nfunc init() { log.SetOutput(nil) }\n", reject: true},
		{name: "linkname", file: "main/alias.go", content: "package main\nimport _ \"unsafe\"\n//go:linkname alias example.com/dep.InstallWriter\nfunc alias()\n", reject: true},
		{name: "assembly reference", file: "dep/extra_arm64.s", content: "TEXT ·callInstaller(SB),$0-0\n BL ·InstallWriter(SB)\n RET\n", reject: true},
		{name: "opaque object", file: "dep/extra_arm64.syso", content: "opaque", reject: true},
		{name: "macro include", file: "dep/extra_arm64.s", content: "#define INC(x) # x \"../external.h\"\nINC(include)\n", reject: true},
		{name: "SWIG input", file: "dep/extra.swig", content: "opaque", reject: true},
		{name: "opaque include", file: "dep/extra_arm64.s", content: "#include \"../external.h\"\n", reject: true},
		{name: "plugin", file: "main/load.go", content: "//go:build special\n\npackage main\nimport _ \"plu\\x67in\"\n", reject: true},
		{name: "installer in checked package", file: "app/setup.go", content: strings.Replace(installer, "package dep", "package app", 1), reject: true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if tc.cgo != "" {
				t.Setenv("CGO_ENABLED", tc.cgo)
			}
			appImports := "import (\n\"net/http\"\n_ \"example.com/dep\"\n)\n"
			mainImports := "import _ \"example.com/app/app\"\n"
			if tc.before == "sibling" {
				appImports = "import \"net/http\"\n"
				mainImports += "import _ \"example.com/dep\"\n"
			}
			files := map[string]string{
				"go.mod":       "module example.com/app\n\ngo 1.24\nrequire example.com/dep v0.0.0\nreplace example.com/dep => ./dep\n",
				"app/serve.go": "package app\n" + appImports + httpSystemWithFreshServer,
				"main/main.go": "package main\n" + mainImports + "func main() {}\n",
				"dep/go.mod":   "module example.com/dep\n\ngo 1.24\n",
				"dep/log.go":   installer,
			}
			if tc.file != "" {
				files[tc.file] = tc.content
			}
			root := writeFiles(t, files)
			_, err := Dir(filepath.Join(root, "app"), Options{})
			if tc.reject {
				if err == nil || !strings.Contains(err.Error(), "log.SetOutput") {
					t.Fatalf("translate = %v, want refusal of log.SetOutput", err)
				}
			} else if err != nil {
				t.Fatal(err)
			}
		})
	}
}
