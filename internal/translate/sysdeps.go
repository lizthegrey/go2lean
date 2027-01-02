package translate

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"maps"
	"path/filepath"
	"slices"
	"strings"
)

// The functions of the other packages of the module in a concurrent program
// (issue #928).
//
// The model of a function of a concurrent program is its instructions, so the
// translator needs the body of each function that the program calls, with types
// that are the same objects as those of the package. The export data has no bodies.
// So for a package with a //lean:system function, sysDeps type-checks the other
// packages of its module from source, and the package itself is checked with these. If
// one of them is not possible to check, all come from the export data, as for a
// package with no concurrent program: then a call of their functions is an error.
//
// What is different in such a function:
//   - a package-level variable is an error (sysDepVars): the state of a concurrent
//     program has none, and the checks for those of the package do not see it;
//   - a //lean: comment says nothing here: it is about the sequential model, which
//     `go2lean gen` makes for that package;
//   - an HTTP server or handler is not one of the program (systemDecl).

// sysDeps is an importer that checks the packages of a module from source.
type sysDeps struct {
	base   types.Importer // reads the export data
	opts   *Options
	fset   *token.FileSet
	module string
	check  func(path string, files []*ast.File, imp types.Importer) (*types.Package, *types.Info, error)
	pkgs   map[string]*types.Package
	infos  []*types.Info
	files  []*ast.File
	// decls are the functions, in the order of the packages and the files.
	decls []*ast.FuncDecl
	dirs  map[string]bool // the directories of the packages, as in the positions
}

// newSysDeps gives the importer for a package with the sources srcs, or nil if the
// package has no concurrent program, or if no other package of its module can be read
// from source.
func newSysDeps(srcs map[string][]byte, opts *Options, fset *token.FileSet, base types.Importer, check func(string, []*ast.File, types.Importer) (*types.Package, *types.Info, error)) *sysDeps {
	module := opts.modules[opts.sourcePkgPath]
	if opts.source || module == "" || opts.Dir == "" {
		return nil
	}
	system := false
	for _, src := range srcs {
		system = system || strings.Contains(string(src), "//lean:system")
	}
	if !system {
		return nil
	}
	d := &sysDeps{base: base, opts: opts, fset: fset, module: module, check: check, pkgs: map[string]*types.Package{}, dirs: map[string]bool{}}
	// All of them or none: with one from the export data, a type would be two types.
	for _, path := range slices.Sorted(maps.Keys(opts.goPackages)) {
		if path == opts.sourcePkgPath || opts.modules[path] != module {
			continue
		}
		if _, err := d.Import(path); err != nil {
			return nil
		}
	}
	if len(d.pkgs) == 0 {
		return nil
	}
	return d
}

// Import implements types.Importer.
func (d *sysDeps) Import(path string) (*types.Package, error) {
	if d.opts.modules[path] != d.module {
		return d.base.Import(path)
	}
	if pkg, ok := d.pkgs[path]; ok {
		if pkg == nil {
			return nil, fmt.Errorf("the package %s cannot be checked from source", path)
		}
		return pkg, nil
	}
	d.pkgs[path] = nil // for a cycle, and for an error
	p := d.opts.goPackages[path]
	if len(p.CgoFiles) > 0 {
		return nil, fmt.Errorf("the package %s uses cgo", path)
	}
	srcs, err := d.opts.readPackage(path)
	if err != nil {
		return nil, err
	}
	names := slices.Sorted(maps.Keys(srcs))
	var files []*ast.File
	for _, name := range names {
		f, err := parser.ParseFile(d.fset, d.shown(name), noLineDirectives(srcs[name]), parser.ParseComments)
		if err != nil {
			return nil, err
		}
		files = append(files, f)
		d.dirs[filepath.Dir(d.shown(name))] = true
	}
	pkg, info, err := d.check(path, files, d)
	if err != nil {
		return nil, err
	}
	d.pkgs[path] = pkg
	d.infos = append(d.infos, info)
	d.files = append(d.files, files...)
	for _, f := range files {
		for _, decl := range f.Decls {
			if fd, ok := decl.(*ast.FuncDecl); ok && fd.Body != nil && fd.Name.Name != "_" && (fd.Recv != nil || fd.Name.Name != "init") {
				d.decls = append(d.decls, fd)
			}
		}
	}
	return pkg, nil
}

// shown gives the name of a file for the positions: from the directory of the
// package if that has no absolute path, as for the files of the package.
func (d *sysDeps) shown(name string) string {
	if filepath.IsAbs(d.opts.Dir) {
		return name
	}
	abs, err := filepath.Abs(d.opts.Dir)
	if err != nil {
		return name
	}
	rel, err := filepath.Rel(abs, name)
	if err != nil {
		return name
	}
	return filepath.Join(d.opts.Dir, rel)
}

// mergeInto adds the types of the code of the packages to info.
func (d *sysDeps) mergeInto(info *types.Info) {
	for _, from := range d.infos {
		maps.Copy(info.Types, from.Types)
		maps.Copy(info.Defs, from.Defs)
		maps.Copy(info.Uses, from.Uses)
		maps.Copy(info.Scopes, from.Scopes)
		maps.Copy(info.Selections, from.Selections)
		maps.Copy(info.Instances, from.Instances)
		maps.Copy(info.Implicits, from.Implicits)
	}
}

// sysFuncs gives the functions that a concurrent program of the package can call,
// by their objects: funcs, which are those of the package, and the functions of the
// other packages of the module.
func (t *translator) sysFuncs(funcs []*ast.FuncDecl) map[types.Object]*ast.FuncDecl {
	byObj := map[types.Object]*ast.FuncDecl{}
	for _, fd := range funcs {
		byObj[t.info.Defs[fd.Name]] = fd
	}
	if t.sysDeps != nil {
		for _, fd := range t.sysDeps.decls {
			byObj[t.info.Defs[fd.Name]] = fd
		}
	}
	return byObj
}

// fromDep tells if the function of a concurrent program is, or is in, one of another
// package.
func (t *translator) fromDep(fd *ast.FuncDecl) bool {
	return t.sysDeps != nil && fd.Body != nil && slices.ContainsFunc(t.sysDeps.files, func(f *ast.File) bool {
		return f.FileStart <= fd.Body.Pos() && fd.Body.Pos() < f.FileEnd
	})
}

// sysLocalVar tells if v is a variable of a function: not a field and not a
// package-level variable.
func sysLocalVar(v *types.Var) bool {
	return !v.IsField() && v.Pkg() != nil && v.Parent() != v.Pkg().Scope()
}

// sysDepVars rejects the package-level variables in a function of another package. A
// variable of the standard library has the rules of the package's own code.
func (t *translator) sysDepVars(fd *ast.FuncDecl) {
	if t.sysLitOf[fd] != nil {
		return // a literal is in the body of its function
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		if v, ok := t.info.Uses[id].(*types.Var); ok && !v.IsField() && !sysLocalVar(v) && !isStdPath(v.Pkg().Path()) {
			t.unsupported(id, "the package-level variable "+v.Name()+" in a function of another package in a concurrent program")
		}
		return true
	})
}

// sysFile gives the name of a file for a message and for the generated file. Two
// packages can have files of one name, so a file of another package has its directory.
func (t *translator) sysFile(filename string) string {
	name := filepath.Base(filename)
	if dir := filepath.Dir(filename); t.sysDeps != nil && t.sysDeps.dirs[dir] {
		if abs, err := filepath.Abs(dir); err == nil {
			name = filepath.Base(abs) + "/" + name
		}
	}
	return name
}

// sysPos gives the file and the line of a place for the generated file.
func (t *translator) sysPos(pos token.Pos) string {
	p := t.fset.Position(pos)
	return fmt.Sprintf("%s:%d", t.sysFile(p.Filename), p.Line)
}
