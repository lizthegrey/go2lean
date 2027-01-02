package translate

import (
	"go/ast"
	"go/build/constraint"
	"go/parser"
	"go/token"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// The packages that the files of the module import, also of another module, and
// that the package that go2lean translates need not import (issue #1365).
//
// A program is a main package and all that it imports. If main is in the module
// of the translated package, moduleFiles has its files, but not those of the
// other modules that it imports, and an init function there can write a variable
// of the standard library too. So the imports of all the files of the module are
// the start, and go list gives the packages from there.

// outsideFiles are the files of these packages that import a package and have the
// name of a variable of watchedVars, with their syntax. pkgs has the import path of the package of each file.
type outsideFiles struct {
	files []*ast.File
	pkgs  []string
	fset  *token.FileSet
	// unread says which package go2lean cannot read, or is "". Then nothing is
	// known of what it writes.
	unread string

	// nodes are all the packages of go list that are not of the standard
	// library, by import path (sharedNodes).
	nodes map[string]*outsideNode
	// failed says why go list gave nothing, or is "".
	failed string
}

// outsideNode is one of these packages. dir is "" if go2lean cannot read it, and
// skip then says that no build has it (notInBuild). asm says that it has assembly files.
type outsideNode struct {
	dir     string
	asm     bool
	imports []string
	skip    bool
}

// outsideFiles gives them for the module at root, computed once in a session.
func (t *translator) outsideFiles(root string) *outsideFiles {
	sh := t.opts.shared
	if sh != nil && sh.outside[root] != nil {
		return sh.outside[root]
	}
	files, _ := t.moduleFiles(root)
	out := findOutside(root, files, t.opts.settings.GOFLAGS)
	if sh != nil {
		if sh.outside == nil {
			sh.outside = map[string]*outsideFiles{}
		}
		sh.outside[root] = out
	}
	return out
}

// watchedVars gives the names of the variables of the standard library whose
// writes systemErrModuleWrite looks for, and of the hooks of httpModuleHook.
func watchedVars() map[string]bool {
	out := map[string]bool{httpClosedName: true, "StdEncoding": true}
	for name := range flagDefaultHooks {
		out[name] = true
	}
	for _, names := range stdSentinelNames() {
		for n := range names {
			out[n] = true
		}
	}
	for _, names := range sysHTTPVars {
		for n := range names {
			out[n] = true
		}
	}
	for _, names := range sysHTTPHooks {
		for n := range names {
			out[n] = true
		}
	}
	return out
}

func findOutside(root string, files []*ast.File, goflags string) *outsideFiles {
	out := &outsideFiles{nodes: map[string]*outsideNode{}}
	var paths []string
	for _, f := range files {
		for _, imp := range f.Imports {
			if p, err := strconv.Unquote(imp.Path.Value); err == nil && p != "C" && !isStdPath(p) && listable(p) {
				paths = append(paths, p)
			}
		}
	}
	slices.Sort(paths)
	paths = slices.Compact(paths)
	if len(paths) == 0 {
		return out
	}
	// The environment is the one of the user: the program can have cgo on, and
	// its files are then others than those that a model has.
	args := []string{"-e", "-deps", "-json=ImportPath,Dir,Imports,GoFiles,CgoFiles,IgnoredGoFiles,SFiles,Standard,Error"}
	modMod := slices.ContainsFunc(splitFlags(goflags), func(f string) bool { return strings.TrimLeft(f, "-") == "mod=mod" })
	if modMod {
		// go list would look for a module for each path and add it to go.mod.
		args = append(args, "-mod=readonly")
	}
	var pkgs []listedPackage
	asked, seen := map[string]bool{}, map[string]bool{}
	for len(paths) > 0 {
		list, err := runGoList(root, nil, slices.Concat(args, []string{"--"}, paths)...)
		if err != nil {
			out.unread = "the packages that the files of the module import, which go2lean cannot read (" + err.Error() + ")"
			out.failed = out.unread
			return out
		}
		for _, p := range paths {
			asked[p] = true
		}
		// -deps follows the imports of the files in the build of the host. The
		// program can be for another platform or have other tags, so the others
		// count too (issue #1477): list what they import until nothing is new.
		var next []string
		for _, p := range list {
			if seen[p.ImportPath] || p.Standard {
				continue
			}
			seen[p.ImportPath] = true
			for _, name := range p.IgnoredGoFiles {
				tagged := taggedImports(filepath.Join(p.Dir, name), name)
				next = append(next, tagged...)
				p.Imports = append(p.Imports, tagged...)
			}
			pkgs = append(pkgs, p)
		}
		paths = slices.DeleteFunc(next, func(p string) bool { return asked[p] || seen[p] })
		slices.Sort(paths)
		paths = slices.Compact(paths)
	}
	watched := regexp.MustCompile(`\b(` + strings.Join(slices.Sorted(maps.Keys(watchedVars())), "|") + `)\b`)
	fset := token.NewFileSet()
	out.fset = fset
	for _, p := range pkgs {
		node := &outsideNode{dir: p.Dir, imports: p.Imports, asm: len(p.SFiles) > 0}
		out.nodes[p.ImportPath] = node
		if p.Dir == "" {
			node.skip = !modMod && p.Error != nil && notInBuild(p.Error.Err)
			if out.unread == "" && !node.skip {
				out.unread = "the package " + p.ImportPath + ", which a file of the module imports, directly or not, and which go2lean cannot read"
			}
			continue
		}
		// IgnoredGoFiles are the files that a build constraint leaves out: they
		// count, as those of the module do.
		for _, name := range slices.Concat(p.GoFiles, p.CgoFiles, p.IgnoredGoFiles) {
			// Most files have none of the names, and to parse those of all the
			// packages of a large module takes long.
			src, err := os.ReadFile(filepath.Join(p.Dir, name))
			if err != nil {
				node.dir = ""
			}
			if err != nil && out.unread == "" {
				out.unread = "the package " + p.ImportPath + ", which a file of the module imports, directly or not, and which go2lean cannot read"
			}
			if !watched.Match(src) {
				continue
			}
			if f := parseModuleFile(fset, filepath.Join(p.Dir, name), name); f != nil {
				out.files = append(out.files, f)
				out.pkgs = append(out.pkgs, p.ImportPath)
			}
		}
	}
	return out
}

// taggedImports gives the imports, not of the standard library, of a file that a
// build constraint leaves out. A file that needs the tag ignore is of no package:
// go mod tidy skips its imports too, so the build need not have them.
func taggedImports(path, name string) []string {
	if !isProgramFile(name) {
		return nil
	}
	f, err := parser.ParseFile(token.NewFileSet(), path, nil, parser.ImportsOnly|parser.ParseComments)
	if err != nil {
		return nil // go build rejects it
	}
	for _, g := range f.Comments {
		for _, c := range g.List {
			if g.Pos() > f.Package || !constraint.IsGoBuild(c.Text) {
				continue
			}
			if x, err := constraint.Parse(c.Text); err == nil && !canBuild(x, true) {
				return nil
			}
		}
	}
	var out []string
	for _, imp := range f.Imports {
		if p, err := strconv.Unquote(imp.Path.Value); err == nil && p != "C" && !isStdPath(p) && listable(p) {
			out = append(out, p)
		}
	}
	return out
}

// canBuild tells if a build without the tag ignore can have a file with the
// constraint x: each other tag can be set or not, so it has the value want, which
// a ! turns around. go mod tidy has the same rule (cmd/go/internal/imports).
func canBuild(x constraint.Expr, want bool) bool {
	switch x := x.(type) {
	case *constraint.TagExpr:
		return x.Tag != "ignore" && want
	case *constraint.NotExpr:
		return !canBuild(x.X, !want)
	case *constraint.AndExpr:
		return canBuild(x.X, want) && canBuild(x.Y, want)
	case *constraint.OrExpr:
		return canBuild(x.X, want) || canBuild(x.Y, want)
	}
	return true
}

// listable tells if the go command can have a package with this import path in
// a module: it has only the characters of one, and is not relative. A pattern
// or a version (x@v1) as an argument of go list means something else.
func listable(path string) bool {
	if path == "" || path[0] == '.' || path[0] == '/' || path[0] == '-' {
		return false
	}
	return !strings.ContainsFunc(path, func(r rune) bool {
		return !(r >= 'a' && r <= 'z' || r >= 'A' && r <= 'Z' || r >= '0' && r <= '9' || strings.ContainsRune("-._~/+", r))
	}) && !strings.Contains(path, "...")
}

// notInBuild tells if an error of go list says that no module of the build has
// the package. go build fails with it too, so a file that imports the package
// is in no program (a test input in testdata, or a file for a tool). Each other
// error, such as a module that is not downloaded, is of a package that a program
// can have. With -mod=mod, go build adds the module, so this does not hold.
func notInBuild(msg string) bool {
	return strings.Contains(msg, "no required module provides package") ||
		strings.Contains(msg, "cannot find module providing package") ||
		strings.Contains(msg, "but does not contain package") ||
		strings.Contains(msg, "is not in std")
}

// programMayUse checks a property of files that can be in one program
// with this package. Include importers and their dependencies, and refuse
// when a relevant package cannot be read. For files outside the module,
// watchedVars must include the names the predicate looks for.
func (t *translator) programMayUse(uses func(*ast.File) bool) bool {
	for _, f := range t.files {
		if uses(f) {
			return true
		}
	}
	if t.opts.Dir == "" {
		return false
	}
	root := moduleRoot(t.opts.Dir)
	if root == "" {
		return false
	}
	outside := t.outsideFiles(root)
	if outside.failed != "" {
		return true
	}
	shared := t.sharedNodes(root)
	files, fs := t.moduleFiles(root)
	for _, f := range files {
		if uses(f) && shared[realPath(filepath.Dir(fs.PositionFor(f.Pos(), false).Filename))] {
			return true
		}
	}
	for path, n := range outside.nodes {
		if n.dir == "" && !n.skip && shared[path] {
			return true
		}
	}
	for i, f := range outside.files {
		if uses(f) && shared[realPath(outside.nodes[outside.pkgs[i]].dir)] {
			return true
		}
	}
	return false
}
