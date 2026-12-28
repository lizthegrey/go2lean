package translate

// Lean modules for the definitions of contracts: //lean:import.
//
// The Lean body of a //lean:def function can name the definitions of a Lean
// module that the user wrote, such as the contract of an assembly routine
// that another tool proves. A comment before the package clause names the
// module, and the generated file imports it:
//
//	//lean:import Bridge
//	package lz4block
//
// An import can change the meaning of the text after it, so the generated
// file ends with go_check_imports (lean/Go2Lean/ImportCheck.lean): the build
// fails if anything but the //lean:def definitions changes with the module.

import (
	"fmt"
	"go/ast"
	"go/types"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// leanModuleRE is the name of a Lean module. The name goes into the
// generated file, so it must not be able to hold other Lean text.
var leanModuleRE = regexp.MustCompile(`^` + leanModulePart + `(\.` + leanModulePart + `)*$`)

const leanModulePart = `([\pL_][\pL\pN_]*|«[^«»\pC]+»)`

// importLine gives the module name of the comment c of g if it is a
// //lean:import line: one before the package clause of f.
func importLine(f *ast.File, g *ast.CommentGroup, c *ast.Comment) (string, bool) {
	kind, text, ok := cutDirective(c)
	return strings.TrimSpace(text), ok && kind == "import" && g.End() <= f.Package
}

// leanImports reads the //lean:import lines of the package. It gives the
// names of the modules, sorted, each one time.
func (t *translator) leanImports() []string {
	var out []string
	for _, f := range t.files {
		for _, g := range f.Comments {
			for _, c := range g.List {
				name, ok := importLine(f, g, c)
				if !ok {
					continue
				}
				last := strings.TrimSuffix(name[strings.LastIndex(name, ".")+1:], "»")
				switch {
				case !leanModuleRE.MatchString(name):
					t.errorf(c.Pos(), "//lean:import needs the name of one Lean module, such as //lean:import Bridge.Asm")
				case strings.HasSuffix(last, "_gen"), strings.HasSuffix(last, "_proofs"):
					t.errorf(c.Pos(), "//lean:import %s: a model cannot import a file that go2lean makes: import the Go package, and go2lean imports its model", name)
				default:
					out = append(out, name)
				}
			}
		}
	}
	slices.Sort(out)
	return slices.Compact(out)
}

// checkDepImports rejects a use of a package with //lean:import: its model
// brings the modules into this one, where go_check_imports cannot leave them
// out.
func (t *translator) checkDepImports() {
	for _, f := range t.files {
		for _, s := range f.Imports {
			path, _ := strconv.Unquote(s.Path.Value)
			p, ok := t.deps[path]
			if !ok {
				continue
			}
			if m := t.depModelOfPkg(p); len(m.leanImports) > 0 {
				t.unsupported(s, fmt.Sprintf("a use of package %s, whose model imports the Lean module %s (//lean:import)", path, m.leanImports[0]))
			}
		}
	}
}

// checkImportsText is the last command of a model with //lean:import. It has
// the signature of each //lean:def definition, for a second build of the
// text without the modules.
func (t *translator) checkImportsText(modules []string) string {
	var defs []*leanDef
	for _, d := range t.leanDefs {
		defs = append(defs, d)
	}
	sortDefs(t, defs)
	var b strings.Builder
	fmt.Fprintf(&b, "go_check_imports [%s]\n", strings.Join(modules, ", "))
	for _, d := range defs {
		head, result := t.leanDefSig(d)
		if result == "" {
			result = t.leanType(d.obj.Type().(*types.Signature).Results().At(0).Type(), d.fd)
		}
		fmt.Fprintf(&b, "  | %s : %s\n", head, result)
	}
	return b.String()
}
