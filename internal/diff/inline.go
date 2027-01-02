package diff

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"strings"
)

// A model imports the models of the packages that its package uses. Lake
// builds them with closed terms, so a stand-in there is printed at the first
// call only (issue #761), and the text of the model does not say which models
// of the library they use (issue #812). So the harness has the text of those
// models in it, in place of the imports.

// A depModel is the model of an imported package: the text of its _gen.lean
// file after the imports.
type depModel struct {
	module, namespace, text string
}

// inlineDeps reads the models that the model gen imports from the Lake project
// in leanDir, each after the ones that it imports itself. rest is gen without
// its imports, and imports are the modules that stay imported: the library,
// and the modules of //lean:import.
//
// Such a module of the user can import a model itself, which Lean cannot have
// two times. Then inline is false, as it is for a model with no file there: the
// harness has to import the models, and deps only tells what is in them.
func inlineDeps(leanDir, gen string) (imports []string, deps []depModel, rest string, inline bool, err error) {
	inline = true
	seen := map[string]bool{}
	var visit func(text string) (string, error)
	visit = func(text string) (string, error) {
		mods, rest := splitImports(text)
		for _, m := range mods {
			if seen[m] {
				continue
			}
			seen[m] = true
			if m == "Go2Lean" || strings.HasPrefix(m, "Go2Lean.") {
				imports = append(imports, m)
				continue
			}
			file := filepath.Join(append([]string{leanDir}, moduleParts(m)...)...) + ".lean"
			if !strings.HasSuffix(file, "_gen.lean") {
				imports = append(imports, m)
				inline = false
				continue
			}
			b, err := os.ReadFile(file)
			if err != nil {
				// Not in this project, or not made yet: Lean finds it or says so.
				imports = append(imports, m)
				inline = false
				continue
			}
			body, err := visit(string(b))
			if err != nil {
				return "", err
			}
			ns := namespaceRE.FindStringSubmatch(body)
			if ns == nil {
				return "", fmt.Errorf("the model %s has no namespace", file)
			}
			deps = append(deps, depModel{module: m, namespace: ns[1], text: body})
		}
		return rest, nil
	}
	rest, err = visit(gen)
	return imports, deps, rest, inline, err
}

var namespaceRE = regexp.MustCompile(`(?m)^namespace (\S+)$`)

// splitImports gives the modules that the import lines of a generated file
// name, and the file without those lines.
func splitImports(text string) (mods []string, rest string) {
	head, tail := text, ""
	if i := strings.Index(text, "\nnamespace "); i >= 0 {
		head, tail = text[:i], text[i:]
	}
	var b strings.Builder
	for _, l := range strings.SplitAfter(head, "\n") {
		if m, ok := strings.CutPrefix(l, "import "); ok {
			mods = append(mods, strings.TrimSpace(m))
			continue
		}
		b.WriteString(l)
	}
	return mods, b.String() + tail
}

// moduleParts splits the name of a Lean module at its dots, but not at the ones
// in «»: «go-toml».x.«v2.1_gen» is go-toml, x and v2.1_gen.
func moduleParts(m string) []string {
	var parts []string
	var b strings.Builder
	quoted := false
	for _, r := range m {
		switch {
		case r == '«' || r == '»':
			quoted = r == '«'
		case r == '.' && !quoted:
			parts = append(parts, b.String())
			b.Reset()
		default:
			b.WriteRune(r)
		}
	}
	return append(parts, b.String())
}

// harnessModel gives the model of a package for the harness, without closed
// terms (noClosedTerms) in it and, if it can have them in its text, in the
// models that it imports. deps are those models.
func harnessModel(leanDir, gen string) (model string, deps []depModel, err error) {
	imports, deps, rest, inline, err := inlineDeps(leanDir, gen)
	if err != nil {
		return "", nil, err
	}
	if !inline || len(deps) == 0 {
		model, err = noClosedTerms(gen)
		return model, deps, err
	}
	var b strings.Builder
	for _, m := range imports {
		b.WriteString("import " + m + "\n")
	}
	b.WriteString("\nset_option compiler.extract_closed false\n")
	for _, d := range deps {
		// The section ends the `open` lines of the file.
		b.WriteString("\nsection\n" + d.text + "\nend\n")
	}
	b.WriteString(rest)
	return b.String(), deps, nil
}
