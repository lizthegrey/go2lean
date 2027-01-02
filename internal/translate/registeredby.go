package translate

import (
	"errors"
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
)

// Code that a package registers which imports the checked one (issue #1432).
//
// main calls log.SetOutput with a writer that calls a function of the checked package a.
// Nothing in a names the writer, so findRegistered, which looks at a and at the packages that
// it imports, does not see it. So if a can run registered code, go2lean looks for the packages
// of the module that can be in one program with a, that import a or a package that a imports,
// and that can register code, themselves or with a function of the module that they call. The
// syntax decides that. It then translates each of these to know the types and the effects of
// what it registers, and asks what of it the functions of a can see.
//
// It does not look at a package of another module: that is an assumption (docs/trust.md).

// registrarNames gives the names of the functions, the variables and the types that code can
// use to register code in one of libs, with the package to import for them, or "" for a method:
// a file can have the value from another package.
func registrarNames(libs library) map[string][]string {
	out := map[string][]string{}
	add := func(lib library, path, name string) {
		if lib&libs != 0 {
			out[name] = append(out[name], path)
		}
	}
	for _, m := range []map[string]library{registrars, tableRegistrars} {
		for key, lib := range m {
			i := strings.LastIndex(key, ".")
			path := key[:i]
			if strings.HasPrefix(path, "(") {
				path = ""
			}
			add(lib, path, key[i+1:])
		}
	}
	for key, lib := range registrarMethods {
		name, _, _ := strings.Cut(key, " ")
		add(lib, "", name)
	}
	add(logOutput, "log", "Default")
	add(flagValues|flagOutput, "flag", "Usage")
	add(flagValues|flagOutput, "flag", "CommandLine")
	add(flagValues|flagOutput, "", "Usage")
	add(randReader, "crypto/rand", "Reader")
	for _, name := range []string{"DefaultClient", "DefaultTransport", "Client", "Transport"} {
		add(httpClient, "net/http", name)
	}
	add(resolver, "net", "DefaultResolver")
	add(resolver, "net", "Resolver")
	return out
}

// mayRegister tells if the file f has one of names, of registrarNames. A read of rand.Reader
// registers nothing: it counts in the place of an assignment and in &rand.Reader, as in
// findRegistered. A read of http.DefaultClient counts, as other code can set a field through it.
func mayRegister(f *ast.File, names map[string][]string) (found bool) {
	imports := map[string]bool{"": true}
	for _, imp := range f.Imports {
		if path, err := strconv.Unquote(imp.Path.Value); err == nil {
			imports[path] = true
		}
	}
	changed := map[*ast.Ident]bool{}
	change := func(places ...ast.Expr) {
		for _, e := range places {
			if e != nil {
				ast.Inspect(e, func(n ast.Node) bool {
					if id, ok := n.(*ast.Ident); ok {
						changed[id] = true
					}
					return true
				})
			}
		}
	}
	ast.Inspect(f, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			change(n.Lhs...)
		case *ast.RangeStmt:
			change(n.Key, n.Value)
		case *ast.UnaryExpr:
			if n.Op == token.AND {
				changed[identOf(ast.Unparen(n.X))] = true
			}
		case *ast.Ident:
			if n.Name != "Reader" || changed[n] {
				found = found || slices.ContainsFunc(names[n.Name], func(path string) bool { return imports[path] })
			}
		}
		return !found
	})
	return found
}

// ownRuns gives the libraries whose registered code the package can run, itself or with a
// function of a package that it imports.
func (t *translator) ownRuns() (libs library) {
	for id := range t.usesInCode() {
		libs |= t.runsLibrary(id)
	}
	for _, p := range t.programImports() {
		for _, u := range t.depModelOfPkg(p).stateUses {
			libs |= u.runs
		}
	}
	return libs
}

// registeringImporters gives the directories of the packages of the module that can register
// code that a function of the package runs, and that can reach a function or the memory of the
// package or of one that it imports.
func (t *translator) registeringImporters() []string {
	if t.regImporters != nil {
		return *t.regImporters
	}
	t.regImporters = &[]string{}
	root := ""
	if t.opts.Dir != "" && !t.opts.Imported {
		root = moduleRoot(t.opts.Dir)
	}
	if root == "" {
		return nil
	}
	libs := t.ownRuns()
	if libs == 0 {
		return nil
	}
	names, can := registrarNames(libs), map[string]bool{}
	files, fset := t.moduleFiles(root)
	inModule := map[string]bool{}
	for _, f := range files {
		dir := realPath(filepath.Dir(fset.PositionFor(f.Pos(), false).Filename))
		inModule[dir] = true
		can[dir] = can[dir] || mayRegister(f, names)
	}
	maps.DeleteFunc(can, func(_ string, ok bool) bool { return !ok })
	if len(can) == 0 {
		return nil
	}
	imports, importers := t.moduleGraph(root)
	own := reachNodes(map[string]bool{realPath(t.opts.Dir): true}, imports)
	maps.DeleteFunc(own, func(dir string, _ bool) bool { return !inModule[dir] })
	shared, above, registering := t.sharedNodes(root), reachNodes(own, importers), reachNodes(can, importers)
	for _, dir := range slices.Sorted(maps.Keys(above)) {
		if !own[dir] && inModule[dir] && shared[dir] && registering[dir] {
			*t.regImporters = append(*t.regImporters, dir)
		}
	}
	return *t.regImporters
}

// importerPkg is the translation of a package that imports the checked one.
type importerPkg struct {
	t   *translator
	err error
}

// importerOf gives the importer in dir, translated once in a session.
func (t *translator) importerOf(dir string) *importerPkg {
	sh := t.opts.shared
	if sh != nil && sh.importers[dir] != nil {
		return sh.importers[dir]
	}
	im := &importerPkg{}
	srcs, opts, err := Load(dir, Options{Version: t.opts.Version, Session: t.opts.Session, Imported: true, looks: t.opts.looks, noCopies: true})
	if err == nil {
		im.t, err = check(srcs, opts)
	}
	if err == nil {
		func() {
			defer func() {
				if r := recover(); r != nil {
					err = im.t.internalError(r)
				}
			}()
			im.t.run() // an error in it says nothing here: the analysis runs before the translation
		}()
	}
	im.err = err
	if sh != nil {
		if sh.importers == nil {
			sh.importers = map[string]*importerPkg{}
		}
		sh.importers[dir] = im
	}
	return im
}

// findImporterRegistered adds the code that the importers of the package register to
// t.registered, after the fixed point of findStateUses.
func (t *translator) findImporterRegistered() {
	dirs := t.registeringImporters()
	if len(dirs) == 0 {
		return
	}
	own := map[string]bool{t.pkg.Path(): true, t.opts.sourcePkgPath: true}
	for _, p := range t.programImports() {
		own[p.Path()] = true
	}
	fns, libs := map[string]bool{}, library(0)
	for fn, u := range t.stateUses {
		if u.runs != 0 {
			fns[funcKey(fn)] = true
			libs |= u.runs
		}
	}
	root := moduleRoot(t.opts.Dir)
	for _, dir := range dirs {
		name := dir
		if rel, err := filepath.Rel(realPath(root), dir); err == nil {
			name = "./" + filepath.ToSlash(rel)
		}
		im := t.importerOf(dir)
		switch {
		case errors.Is(im.err, ErrNoGoFiles):
			continue // not in this build
		case im.err != nil:
			why, _, _ := strings.Cut(im.err.Error(), "\n")
			t.registered = append(t.registered, &registered{lib: libs, at: "in the package in " + name, use: newStateUse(), importer: true, why: "is not known, as go2lean cannot read this package (" + why + ")"})
			continue
		}
		for _, o := range im.t.registeredFor(own, t.pkg.Path(), fns) {
			o.at += ", in the package in " + name + ", which imports this one"
			t.registered = append(t.registered, o)
		}
	}
}

// registeredFor gives what the code that the package registers does to what the functions fns of
// the package path can see, if own are that package and the ones that it imports.
func (t *translator) registeredFor(own map[string]bool, path string, fns map[string]bool) (out []*registered) {
	seen := []*types.Var{}
	for _, p := range t.programImports() {
		if !own[p.Path()] {
			continue
		}
		visit := func(fn *types.Func) {
			if p.Path() == path && fns[funcKey(fn)] {
				seen = append(seen, allParams(fn.Signature())...)
			}
		}
		for _, name := range p.Scope().Names() {
			switch o := p.Scope().Lookup(name).(type) {
			case *types.Var:
				seen = append(seen, o)
			case *types.Func:
				visit(o)
			case *types.TypeName:
				if n, ok := types.Unalias(o.Type()).(*types.Named); ok {
					for m := range n.Methods() {
						visit(m)
					}
				}
			}
		}
	}
	t.seenBelow = &seen
	defer func() { t.seenBelow = nil }()
	for _, r := range t.registered {
		o := &registered{lib: r.lib, at: r.at, use: newStateUse(), importer: true}
		o.use.runs = r.use.runs
		switch {
		case r.lib&randReader != 0:
			o.why = r.why
		case slices.ContainsFunc(slices.Collect(maps.Keys(r.use.changes)), func(p string) bool { return own[p] }):
			o.why = "changes a package-level variable or the heap"
		case r.use.held && slices.ContainsFunc(seen, func(v *types.Var) bool { return holdsVisible(v.Type()) }),
			slices.ContainsFunc(r.mem, func(ty types.Type) bool { return ty == nil || t.visible(ty, r.lib) }), r.std && t.stdVisible(r.lib):
			o.why = "writes memory that other code can have"
		}
		out = append(out, o)
	}
	return out
}
