package main

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"go/ast"
	"go/parser"
	"go/scanner"
	"go/token"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"github.com/kitproj/go2lean/internal/translate"
)

// The definitions that a contract uses (issue #2032). The text of a contract can stay the same
// while it gets weaker, if a //lean:def function or a constant that it names changes. So an entry
// of the lock has a line for each //lean:def function, constant and package-level variable that
// its contract names, also through another one:
//
//	uses <kind> <name> <text>
//
// The names are looked up in the source, without type-checking it. Where the source does not say
// what a name means, such as x.M for a method, each definition with that name counts: the lock can
// have a line too many, and not one too few.
//
// A type counts only in the value of a constant or a variable (^T(0), T{1, 2}). The lock does
// not have: another type of a contract, a name of a package of another module, what a function
// gives to a variable, and a Lean module (//lean:import).

// A lockDecl is a definition that a contract can name.
type lockDecl struct {
	kind, name string // def, const, var or type; T.M for a method
	text       string
	file       *lockSrc
	expr       string // what to look for names in: Go, or Lean for a def
}

// A lockSrc is a file, for the names of its imports.
type lockSrc struct {
	pkg     *lockPkg
	imports []*ast.ImportSpec
}

// A lockPkg is the definitions of a package.
type lockPkg struct {
	rel, name string
	root      *goPackage // a package of the same module
	decls     map[string][]*lockDecl
	methods   map[string][]*lockDecl // the //lean:def methods, by the name after the dot
	imports   []*ast.ImportSpec      // of all its files
}

// lockPkgs reads each package once, by its path from the root of the module.
type lockPkgs map[string]*lockPkg

// add records the package that holds files.
func (ps lockPkgs) add(pkg *goPackage, rel string, fset *token.FileSet, files []*ast.File) *lockPkg {
	p := &lockPkg{rel: rel, root: pkg, decls: map[string][]*lockDecl{}, methods: map[string][]*lockDecl{}}
	ps[pkg.Module.Dir+"\x00"+rel] = p
	for _, f := range files {
		p.name = f.Name.Name
		p.imports = append(p.imports, f.Imports...)
		src := &lockSrc{pkg: p, imports: f.Imports}
		for _, d := range f.Decls {
			switch d := d.(type) {
			case *ast.FuncDecl:
				if def := defDecl(fset, d); def != nil {
					def.file = src
					p.decls[def.name] = append(p.decls[def.name], def)
					if d.Recv != nil {
						p.methods[d.Name.Name] = append(p.methods[d.Name.Name], def)
					}
				}
			case *ast.GenDecl:
				for _, def := range genDecls(fset, d) {
					def.file = src
					p.decls[def.name] = append(p.decls[def.name], def)
				}
			}
		}
	}
	return p
}

// imported gives the package of the same module that spec imports, or nil.
func (ps lockPkgs) imported(from *lockPkg, spec *ast.ImportSpec) *lockPkg {
	path, err := strconv.Unquote(spec.Path.Value)
	if err != nil {
		return nil
	}
	mod := from.root.Module
	rel, ok := strings.CutPrefix(path, mod.Path)
	if !ok || rel != "" && rel[0] != '/' {
		return nil
	}
	rel = strings.TrimPrefix(rel, "/")
	if rel == "" {
		rel = "."
	}
	key := mod.Dir + "\x00" + rel
	if p, ok := ps[key]; ok {
		return p
	}
	ps[key] = nil
	names, err := translate.GoFiles(filepath.Join(mod.Dir, filepath.FromSlash(rel)))
	if err != nil {
		return nil // such as a nested module; check reports a package that does not build
	}
	fset := token.NewFileSet()
	var files []*ast.File
	for _, n := range names {
		f, err := parser.ParseFile(fset, n, nil, parser.ParseComments|parser.SkipObjectResolution)
		if err != nil {
			return nil
		}
		files = append(files, f)
	}
	return ps.add(from.root, rel, fset, files)
}

// reach gives the package, and the packages of the same module that it imports, directly or
// through another one.
func (ps lockPkgs) reach(p *lockPkg) []*lockPkg {
	out := []*lockPkg{p}
	for i := 0; i < len(out); i++ {
		for _, spec := range out[i].imports {
			if q := ps.imported(out[i], spec); q != nil && !slices.Contains(out, q) {
				out = append(out, q)
			}
		}
	}
	return out
}

// defDecl gives the definition of a //lean:def function, or nil.
func defDecl(fset *token.FileSet, fd *ast.FuncDecl) *lockDecl {
	if fd.Doc == nil {
		return nil
	}
	var lines []string
	for _, c := range fd.Doc.List {
		// As defDirective of the translator reads it. The layout is a part of Lean text.
		if rest, ok := strings.CutPrefix(c.Text, "//lean:def"); ok && (rest == "" || rest[0] == ' ') {
			lines = append(lines, strings.TrimRight(strings.TrimPrefix(rest, " "), " \t\r"))
		}
	}
	if lines == nil {
		return nil
	}
	sig := *fd
	sig.Doc, sig.Body = nil, nil
	d := &lockDecl{kind: "def", name: funcName(fd), expr: strings.Join(lines, "\n")}
	// A line break cannot be in a line of the lock.
	d.text = declText(printNode(fset, &sig)) + " := " + strings.ReplaceAll(strings.ReplaceAll(d.expr, `\`, `\\`), "\n", `\n`)
	return d
}

// paramNames gives the names of the receiver, the parameters and the results.
func paramNames(fd *ast.FuncDecl) map[string]bool {
	out := map[string]bool{}
	for _, l := range []*ast.FieldList{fd.Recv, fd.Type.Params, fd.Type.Results} {
		if l == nil {
			continue
		}
		for _, f := range l.List {
			for _, n := range f.Names {
				out[n.Name] = true
			}
		}
	}
	return out
}

// genDecls gives the constants, variables and types of a declaration.
func genDecls(fset *token.FileSet, d *ast.GenDecl) (out []*lockDecl) {
	var last *ast.ValueSpec // a constant with no value has the one before it
	for iota, s := range d.Specs {
		switch s := s.(type) {
		case *ast.TypeSpec:
			text := strings.TrimSpace(strings.TrimPrefix(specText(fset, s), s.Name.Name))
			out = append(out, &lockDecl{kind: "type", name: s.Name.Name, text: text, expr: text})
		case *ast.ValueSpec:
			from := s
			if d.Tok == token.CONST {
				if len(s.Values) == 0 && s.Type == nil && last != nil {
					from = last
				} else {
					last = s
				}
			}
			for i, n := range s.Names {
				var text, expr string
				if from.Type != nil {
					text = specText(fset, from.Type) + " "
				}
				switch {
				case len(s.Names) > 1 && len(from.Values) == 1: // var a, b = f()
					expr = specText(fset, from.Values[0])
					text += fmt.Sprintf("= %s (value %d)", expr, i)
				case i < len(from.Values):
					v := specText(fset, from.Values[i])
					expr = v
					text += "= " + v
					if d.Tok == token.CONST && hasName(v, "iota") {
						text += fmt.Sprintf(" (iota = %d)", iota)
					}
				}
				out = append(out, &lockDecl{kind: d.Tok.String(), name: n.Name, text: strings.TrimSpace(text), expr: expr})
			}
		}
	}
	return out
}

// specText prints a part of a declaration on one line, without its comments.
func specText(fset *token.FileSet, n ast.Node) string {
	return declText(rawNode(fset, n))
}

// declText puts Go code on one line: one space where there are some, and no comments. The inside
// of a string stays as it is.
func declText(src string) string {
	var sc scanner.Scanner
	fset := token.NewFileSet()
	f := fset.AddFile("", fset.Base(), len(src))
	sc.Init(f, []byte(src), nil, 0)
	var b strings.Builder
	end := 0
	semi := false // the end of a line, which is nothing before a closing bracket
	for {
		pos, tok, lit := sc.Scan()
		if tok == token.EOF {
			return b.String()
		}
		if tok == token.SEMICOLON {
			semi = true
			continue
		}
		off := f.Offset(pos)
		switch {
		case semi && tok != token.RPAREN && tok != token.RBRACE:
			b.WriteString("; ")
		case b.Len() > 0 && off > end:
			b.WriteString(" ")
		}
		semi = false
		text := lit
		if !tok.IsLiteral() && !tok.IsKeyword() {
			text = tok.String()
		}
		end = off + len(text)
		if tok == token.STRING && strings.Contains(lit, "\n") {
			if s, err := strconv.Unquote(lit); err == nil {
				text = strconv.Quote(s)
			}
		}
		b.WriteString(text)
	}
}

// goNames calls f for each name in Go code or in a contract. x is the name before the dot, if sel
// is the name after one. A selector of something else, such as f().M, has x = "".
func goNames(src string, f func(name, x string, sel bool)) {
	var sc scanner.Scanner
	fset := token.NewFileSet()
	sc.Init(fset.AddFile("", fset.Base(), len(src)), []byte(src), nil, 0)
	prev, x := token.ILLEGAL, ""
	for {
		_, tok, lit := sc.Scan()
		if tok == token.EOF {
			return
		}
		switch {
		case tok == token.IDENT && prev == token.PERIOD:
			f(lit, x, true)
			x = ""
		case tok == token.IDENT:
			f(lit, "", false)
			x = lit
		case tok != token.PERIOD:
			x = ""
		}
		prev = tok
	}
}

func hasName(src, name string) (found bool) {
	goNames(src, func(n, _ string, sel bool) { found = found || n == name && !sel })
	return found
}

// leanNameRE is a part of a Lean name between dots.
var leanNameRE = regexp.MustCompile(`[\pL_][\pL\pN_]*`)

// usesOf gives the lines of the lock for the definitions that the lines of a contract name. local
// is the constants in the function around a literal.
func (ps lockPkgs) usesOf(src *lockSrc, lines []string, params map[string]bool, local []*lockDecl) []string {
	seen := map[*lockDecl]bool{}
	var out []string
	var use func(ds []*lockDecl, types bool)
	// inGo looks for the names of Go code in the file from.
	inGo := func(from *lockSrc, text string, params map[string]bool, types bool) {
		goNames(text, func(name, x string, sel bool) {
			switch {
			case !sel && !params[name]:
				use(from.pkg.decls[name], types)
				if from == src {
					for _, d := range local {
						if d.name == name {
							use([]*lockDecl{d}, types)
						}
					}
				}
				for _, i := range from.imports {
					if i.Name != nil && i.Name.Name == "." {
						if p := ps.imported(from.pkg, i); p != nil {
							use(p.decls[name], types)
						}
					}
				}
			case sel:
				use(from.pkg.methods[name], types)
				if x == "" || params[x] {
					return
				}
				for _, i := range from.imports {
					if i.Name != nil && i.Name.Name != x {
						continue
					}
					if p := ps.imported(from.pkg, i); p != nil && (i.Name != nil || p.name == x) {
						use(p.decls[name], types)
					}
				}
			}
		})
	}
	use = func(ds []*lockDecl, types bool) {
		for _, d := range ds {
			if seen[d] || d.kind == "type" && !types {
				continue
			}
			seen[d] = true
			name := d.name
			if d.file.pkg != src.pkg {
				name = d.file.pkg.rel + "." + name
			}
			text := d.text
			if len(text) > 300 {
				sum := sha256.Sum256([]byte(text))
				text = "sha256:" + hex.EncodeToString(sum[:])
			}
			out = append(out, strings.TrimSpace("uses "+d.kind+" "+name+" "+text))
			if d.kind != "def" {
				inGo(d.file, d.expr, nil, true)
				continue
			}
			// Lean finds a name in a namespace around the text, and x.ok by the type of x. So each
			// part of a name can be a definition of each package that the model imports, also if
			// it is the name of a parameter too: k.one one. A constant of another package does not
			// count: the models have its value, and no name for it.
			pkgs := ps.reach(d.file.pkg)
			for _, name := range leanNameRE.FindAllString(d.expr, -1) {
				for i, p := range pkgs {
					use(slices.DeleteFunc(slices.Clone(p.decls[name]), func(c *lockDecl) bool { return i > 0 && c.kind == "const" }), false)
					use(p.methods[name], false)
				}
			}
		}
	}
	for _, l := range lines {
		kind, text, _ := strings.Cut(l, " ")
		switch kind {
		case "trusted", "may_block", "weak", "may_panic", "same_pointers":
			continue // the text is a reason
		case "callee":
			// The names are those of the parameters of the called function.
			inGo(src, text, nil, false)
		default:
			inGo(src, text, params, false)
		}
	}
	slices.Sort(out)
	return slices.Compact(out)
}

// localConsts gives the constants in the body of a function.
func localConsts(fset *token.FileSet, src *lockSrc, fd *ast.FuncDecl) (out []*lockDecl) {
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if d, ok := n.(*ast.GenDecl); ok && d.Tok == token.CONST {
			for _, c := range genDecls(fset, d) {
				c.file = src
				out = append(out, c)
			}
		}
		return true
	})
	return out
}

// usesProblem says how the definitions that a contract uses differ from the lock, or gives "". A
// definition that only one of the two uses is fine if the text of the contract says why: a line
// that is gone or new. check looks at those lines.
func usesProblem(old, cur *lockEntry) string {
	gone, added := multisetDiff(old.uses, cur.uses)
	if len(gone)+len(added) == 0 {
		return ""
	}
	name := func(u string) string { return strings.Join(strings.Fields(u)[1:3], " ") }
	linesGone, linesAdded := multisetDiff(old.lines, cur.lines)
	var parts []string
	for _, u := range gone {
		if len(linesGone) == 0 || slices.ContainsFunc(added, func(a string) bool { return name(a) == name(u) }) {
			parts = append(parts, "- "+strings.TrimPrefix(u, "uses "))
		}
	}
	for _, u := range added {
		if len(linesAdded) == 0 || slices.ContainsFunc(gone, func(g string) bool { return name(g) == name(u) }) {
			parts = append(parts, "+ "+strings.TrimPrefix(u, "uses "))
		}
	}
	if len(parts) == 0 {
		return ""
	}
	return "a definition that the contract uses changed, so the same text can mean less (" + strings.Join(parts, "; ") + ")"
}
