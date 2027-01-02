package translate

import (
	"errors"
	"go/ast"
	"go/types"
	"maps"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
)

// Nodes that another package of the module shares (issue #1532).
//
// A package that imports the checked one can put a slice in a //lean:heap node of it, give the
// node to it, and then give it the same slice as an argument: k.Set(&k.Node{B: b}); k.F(b). The
// code of the checked package is right, and no contract holds for such a caller. Where go2lean
// can see the caller, it is an error, as in the package itself (sharedNode). A caller out of
// the module is an assumption (docs/trust.md).

// checkImporterNodes rejects the variables nodeVars, which change and can reach a node, if a
// package of the module that imports this one gives a node of it memory that is not new.
func (t *translator) checkImporterNodes(nodeVars []*ast.Ident, vars map[types.Object]*ast.ValueSpec) {
	nodeVars = slices.DeleteFunc(slices.Clone(nodeVars), func(id *ast.Ident) bool { return t.stateRejected[vars[t.info.Defs[id]]] })
	if len(nodeVars) == 0 {
		return
	}
	for _, dir := range t.importersInModule(false) {
		at := t.importerShares(dir)
		if at == "" {
			continue
		}
		for _, id := range nodeVars {
			vs := vars[t.info.Defs[id]]
			if t.stateRejected[vs] {
				continue
			}
			what := "the package-level variable " + id.Name + ", which can reach a //lean:heap node that shares memory with another package"
			t.unsupportedFix(vs, what, what+": "+at+", and the model, which does not have that package, would not see a change through the other name (issue #1532)",
				"Give the node a copy there: slices.Clone(x) or maps.Clone(x).")
			t.stateRejected[vs] = true
		}
		return
	}
}

// importerLooks has the packages of the module that go2lean read since they import the checked one,
// by directory, and the graph of each module, by its root.
type importerLooks struct {
	// off: the run is itself for such a package, or for one below it. It looks for no importers,
	// or it would not end.
	off  bool
	read map[string]*importerRead
	// session has the analysis of the packages below them. It is not the one of the run: there
	// off is not set.
	session *Session
	graphs  map[string]*importerGraph
}

// importerRead is a package of the module, or why go2lean cannot read it. Both are empty if it is
// not in this build.
type importerRead struct {
	t   *translator
	why string
}

// importerGraph has the packages of a module by directory, or by path if that is not known: those
// in the module, those that import unsafe, reflect or C or have a function in assembly, and the
// packages that import each one.
type importerGraph struct {
	inModule, unsafe map[string]bool
	importers        map[string][]string
}

// importerGraphOf gives the graph of the module at root.
func (t *translator) importerGraphOf(root string) *importerGraph {
	if g := t.opts.looks.graphs[root]; g != nil {
		return g
	}
	g := &importerGraph{inModule: map[string]bool{}, unsafe: map[string]bool{}}
	files, fset := t.moduleFiles(root)
	for _, f := range files {
		dir := realPath(filepath.Dir(fset.PositionFor(f.Pos(), false).Filename))
		g.inModule[dir] = true
		for _, imp := range f.Imports {
			path, _ := strconv.Unquote(imp.Path.Value)
			if givesUnsafe(path) {
				g.unsafe[dir] = true
			}
		}
	}
	// moduleFiles has no file without imports. A function with no body needs an assembly file,
	// which can be empty, as for //go:linkname.
	walkModule(root, func(path, name string) {
		if strings.HasSuffix(name, ".s") {
			g.unsafe[realPath(filepath.Dir(path))] = true
		}
	})
	outside := t.outsideFiles(root)
	for path, n := range outside.nodes {
		if n.asm || slices.ContainsFunc(n.imports, givesUnsafe) {
			if n.dir != "" {
				path = realPath(n.dir)
			}
			g.unsafe[path] = true
		}
	}
	_, g.importers = t.moduleGraph(root)
	if outside.unread != "" {
		g.unsafe = nil // go2lean does not know
	}
	if t.opts.looks.graphs == nil {
		t.opts.looks.graphs = map[string]*importerGraph{}
	}
	t.opts.looks.graphs[root] = g
	return g
}

// givesUnsafe tells if a package with the import path can give a program an unsafe.Pointer.
func givesUnsafe(path string) bool { return path == "unsafe" || path == "reflect" || path == "C" }

// importersInModule gives the directories of the packages of the module that import this one,
// directly or not. If text is true, it leaves out those that cannot make a string with unsafe or in assembly.
func (t *translator) importersInModule(text bool) []string {
	if t.opts.Dir == "" || t.opts.source || t.opts.looks.off {
		return nil
	}
	root := moduleRoot(t.opts.Dir)
	if root == "" {
		return nil
	}
	g, own := t.importerGraphOf(root), realPath(t.opts.Dir)
	makers := map[string]bool{}
	if text && g.unsafe != nil {
		makers = reachNodes(t.textMakersIn(g, own), g.importers)
	}
	var out []string
	for dir := range reachNodes(map[string]bool{own: true}, g.importers) {
		if dir != own && g.inModule[dir] && (!text || g.unsafe == nil || makers[dir]) {
			out = append(out, dir)
		}
	}
	slices.Sort(out)
	return out
}

// textMakersIn gives the packages of g.unsafe without this one and those below it that give no
// string that shares memory to another package, and nothing to make one with.
func (t *translator) textMakersIn(g *importerGraph, own string) map[string]bool {
	out := maps.Clone(g.unsafe)
	if out[own] && len(t.sharedTexts().gives) == 0 && t.sharedTexts().lost == nil && !givesPointer(t.pkg) {
		delete(out, own)
	}
	for _, p := range t.programImports() {
		dir := p.Path()
		if d := t.opts.goPackages[dir].Dir; d != "" {
			dir = realPath(d)
		}
		if out[dir] && !givesPointer(p) && (t.isDep(p) || t.otherModule(p)) {
			if d := t.depFactsOf(p); d.givesText != nil && len(d.givesText) == 0 && !d.losesText {
				delete(out, dir)
			}
		}
	}
	return out
}

// givesPointer tells if something that the package declares has an unsafe.Pointer or a type of
// package reflect in its type: another package can then make a string of memory, and import neither.
func givesPointer(p *types.Package) (found bool) {
	seen := map[types.Type]bool{}
	var look func(ty types.Type)
	look = func(ty types.Type) {
		if found || ty == nil || seen[ty] {
			return
		}
		typesIn(ty, func(ty types.Type) {
			if found || seen[ty] {
				return
			}
			seen[ty] = true
			n, _ := ty.(*types.Named)
			if isUnsafePointer(ty) || n != nil && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "reflect" {
				found = true
				return
			}
			if n != nil && n.Obj().Pkg() == p {
				for m := range n.Methods() {
					look(m.Type())
				}
			}
			switch u := ty.Underlying().(type) {
			case *types.Signature:
				look(u.Params())
				look(u.Results())
			case *types.Interface:
				for m := range u.Methods() {
					look(m.Type())
				}
			}
		})
	}
	for _, name := range p.Scope().Names() {
		look(p.Scope().Lookup(name).Type())
	}
	return found
}

// lookAtImporter gives the package in dir and its name for a message, or why go2lean cannot read
// it. Both are nil and "" if it is not in this build.
func (t *translator) lookAtImporter(dir string) (it *translator, name, why string) {
	name = dir
	if rel, err := filepath.Rel(realPath(moduleRoot(t.opts.Dir)), dir); err == nil {
		name = "./" + filepath.ToSlash(rel)
	}
	looks := t.opts.looks
	r := looks.read[dir]
	if r == nil {
		r = &importerRead{}
		// These packages have types of their own, so the marks are only for these looks.
		if looks.session == nil {
			looks.session = NewSession()
		}
		srcs, opts, err := Load(dir, Options{Version: t.opts.Version, Session: looks.session, Imported: true, looks: &importerLooks{off: true}})
		if err == nil {
			r.t, err = check(srcs, opts)
		}
		if err != nil {
			r.t = nil
			if !errors.Is(err, ErrNoGoFiles) {
				r.why, _, _ = strings.Cut(err.Error(), "\n")
			}
		}
		if looks.read == nil {
			looks.read = map[string]*importerRead{}
		}
		looks.read[dir] = r
	}
	if r.why != "" {
		return nil, name, "go2lean cannot read the package in " + name + ", which imports this one (" + r.why + ")"
	}
	return r.t, name, ""
}

// importerShares says where the package in dir gives a node of this package memory that is not
// new, or gives "".
func (t *translator) importerShares(dir string) string {
	it, name, why := t.lookAtImporter(dir)
	if it == nil {
		return why
	}
	path := t.opts.sourcePkgPath
	marked := it.marked
	it.markNodesOf(t.pkg, path)
	defer func() { it.marked = marked }()
	at, todo, seen := "", []*ast.FuncDecl{it.initCode()}, map[*ast.FuncDecl]bool{}
	it.eachFunc(func(fd *ast.FuncDecl, _ *types.Func) {
		if fd.Body != nil && (it.namesNodeOf(fd.Body, path) || it.namesReflect(fd.Body)) {
			todo = append(todo, fd)
		}
	})
	for len(todo) > 0 && at == "" {
		fd := todo[0]
		todo = todo[1:]
		if fd == nil || seen[fd] || fd == it.initValues && !it.namesNodeOf(fd.Body, path) && !it.namesReflect(fd.Body) {
			continue
		}
		seen[fd] = true
		// A function that gets the node in a T or an any does not name its type.
		n := it.sharedNode(fd, path, func(fn *types.Func) {
			if takesAny(fn) || fn.Origin().Signature().TypeParams() != nil || fn.Origin().Signature().RecvTypeParams() != nil {
				todo = append(todo, it.declOf(fn.Origin()))
			}
		})
		if n != nil {
			what := fd.Name.Name
			if fd == it.initValues {
				what = "the initial value"
			}
			at = what + " at " + it.filePos(n.Pos()) + ", in the package in " + name + ", gives a slice, a map or the address of a place of a node a second name"
		}
	}
	return at
}

// takesAny tells if the function can get a node in a parameter whose type does not name one: an
// interface or a type parameter.
func takesAny(fn *types.Func) bool {
	return slices.ContainsFunc(allParams(fn.Origin().Signature()), func(p *types.Var) bool { return hidesType(p.Type()) })
}

// hidesType tells if a value of type ty can have in it a value of a type that ty does not name.
func hidesType(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) {
		_, isFunc := ty.Underlying().(*types.Signature)
		found = found || isFunc || isTypeParam(ty) || types.IsInterface(ty) && !isContext(ty)
		if n, ok := ty.(*types.Named); ok && n.TypeArgs() != nil {
			for a := range n.TypeArgs().Types() {
				found = found || isTypeParam(a)
			}
		}
	})
	return found
}

// namesReflect tells if the body uses the package reflect or unsafe, which can get a node from an
// any and copy it with no name of its type.
func (t *translator) namesReflect(body ast.Node) (found bool) {
	ast.Inspect(body, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			p, _ := t.info.Uses[id].(*types.PkgName)
			found = found || p != nil && (p.Imported() == types.Unsafe || p.Imported().Path() == "reflect")
		}
		return !found
	})
	return found
}

// markNodesOf marks the types of the import path that are nodes in p, the same package.
func (t *translator) markNodesOf(p *types.Package, path string) {
	marked := slices.Clone(t.markedTypes())
	for _, q := range t.importsOf(t.pkg) {
		if q.Path() != path {
			continue
		}
		for _, name := range p.Scope().Names() {
			if tn, ok := p.Scope().Lookup(name).(*types.TypeName); ok && heapNamed(tn.Type()) != nil {
				if o, ok := q.Scope().Lookup(name).(*types.TypeName); ok {
					heapMarked.Store(o, true)
					marked = append(marked, o)
				}
			}
		}
	}
	t.marked = &marked
}

// namesNodeOf tells if an expression in the body has a type that can reach a node with a type
// of the package path.
func (t *translator) namesNodeOf(body ast.Node, path string) (found bool) {
	ast.Inspect(body, func(n ast.Node) bool {
		if e, ok := n.(ast.Expr); ok && !found && t.typeOf(e) != nil {
			typesIn(t.typeOf(e), func(ty types.Type) {
				h := heapNamed(ty)
				found = found || h != nil && h.Obj().Pkg() != nil && h.Obj().Pkg().Path() == path
			})
		}
		return !found
	})
	return found
}

// importerTexts says where a package of the module that imports this one makes a string of shared
// memory with unsafe that this package can get, or gives "" (see omitted_text.go).
func (t *translator) importerTexts() string {
	for _, dir := range t.importersInModule(true) {
		it, name, why := t.lookAtImporter(dir)
		if it == nil {
			if why != "" {
				return why
			}
			continue
		}
		at := it.sharedTexts().lost
		if at != nil && it.givesTextTo(t.opts.sourcePkgPath, holdsText) {
			return "the package in " + name + ", which imports this one, makes such a string at " + it.filePos(at.Pos())
		}
		// An interface in a parameter can run a method that gives such a string.
		if m := it.textMethod(t.opts.sourcePkgPath); m != "" && it.givesTextTo(t.opts.sourcePkgPath, hidesType) {
			return "the package in " + name + ", which imports this one, can give it a value with the method " + m + ", which makes such a string"
		}
	}
	return ""
}

// textMethod gives a method of the package, or of one below it other than path, that gives a string
// that shares memory, or "".
func (t *translator) textMethod(path string) string {
	for _, m := range t.allMethods() {
		if t.sharedTexts().gives[m] {
			return funcKey(m)
		}
	}
	for _, p := range t.codeImports() {
		if p.Path() == path {
			continue
		}
		d := t.depFactsOf(p)
		if d.givesText == nil {
			return "of the package " + p.Path() + " that go2lean cannot read"
		}
		for _, key := range slices.Sorted(maps.Keys(d.givesText)) {
			if strings.Contains(key, ".") {
				return p.Name() + "." + key
			}
		}
	}
	return ""
}

// givesTextTo tells if the code of the package names something that can take a string to the
// package path: a function with a string in a parameter, a variable or a field, of that package
// or of one that imports it. holds tells if a value of a type can have the string.
func (t *translator) givesTextTo(path string, holds func(types.Type) bool) bool {
	to := map[*types.Package]bool{}
	takes := func(p *types.Package) bool {
		if p == nil || p == t.pkg {
			return false
		}
		if _, ok := to[p]; !ok {
			to[p] = p.Path() == path || slices.ContainsFunc(t.importsOf(p), func(q *types.Package) bool { return q.Path() == path })
		}
		return to[p]
	}
	for _, o := range t.usesInCode() {
		switch o := o.(type) {
		case *types.Var:
			if takes(o.Pkg()) && holds(o.Type()) {
				return true
			}
		case *types.Func:
			if takes(o.Pkg()) && holds(o.Signature().Params()) {
				return true
			}
		}
	}
	return false
}
