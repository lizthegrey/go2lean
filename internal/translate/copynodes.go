package translate

import (
	"bytes"
	"cmp"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"maps"
	"regexp"
	"slices"
	"strings"
	"sync"
)

// The nodes of another package of the module (#1850).
//
// The model has the nodes of a //lean:heap type in the state of the package that declares it,
// so an importer cannot have them (depnode.go). copyNodes gives the importer a copy of the
// declarations in its own package, before the translation:
//
//	package cache                          package cache
//
//	type Cache struct {                    type Cache struct {
//		l *internal.List                       l *internal_List
//	}                                      }
//	internal.NewList()                     internal_NewList()
//
//	                                       type internal_List struct { … }
//	                                       func internal_NewList() *internal_List { … }
//	                                       func (l *internal_List) Len() int { … }
//
// The model then has two stores for the nodes that are one in Go, so no other code may write a
// node that the importer has: collect and into refuse a variable that can have one, and
// checkNodeCopies refuses a second copy.
//
// The copy has the marked types, all their methods, and the functions that use a marked type
// and that the importer calls, itself or through a copy. The rest of the package stays where it
// is. A package in the middle, which has the nodes of another one in its struct types and marks no
// type, has a copy of the same kind: of these struct types, their methods and the functions that
// use them (carriers, #1902). Its code then has the nodes of the other package, and these are
// copied next. A struct with a node in it has no form in an interface either. The two programs do the same in Go, as long as nothing sees the identity of the types:
// go2lean has no node as an interface value, and the copy has no reflect, runtime or unsafe.
//
// Each name and each expression must mean the same in the new package (same), and a copy that
// needs anything else of its package is not made (why).

// nodeCopies is what copyNodes did.
type nodeCopies struct {
	// types are the positions of the types of the new package that are a copy.
	types map[token.Pos]bool
	// before are the packages with the code before a copy: the importer, and each package that a
	// copy is of. Its files have the positions of the new ones.
	before []*types.Package
	// carriers are the names of the copied types that have a node in them and are none.
	carriers []string
	// from are the paths of the packages that the copies are of.
	from []string
	// why says for the path of an imported package why go2lean does not copy its nodes.
	why map[string]string
	// through is the text of middle.
	through map[string]string
}

// reason gives the end of an error for a node of the package p.
func (c *nodeCopies) reason(p *types.Package) string {
	if c == nil || c.why[p.Path()] == "" {
		return ""
	}
	return "; go2lean cannot copy the nodes of " + p.Path() + " into this package: " + c.why[p.Path()]
}

// middle gives the end of an error for two copies of the nodes of the package with the path: why a
// package that has them in its types has no copy here, or "".
func (c *nodeCopies) middle(path string) string {
	if c == nil {
		return ""
	}
	return c.through[path]
}

// copiedTypes has the types that are a copy, as heapMarked has the marked types.
var copiedTypes sync.Map

// IsCopiedNode tells if the type is a copy of a type of another package: the source of the
// program does not have its name.
func IsCopiedNode(tn *types.TypeName) bool {
	_, ok := copiedTypes.Load(tn)
	return ok
}

// mark records the type of the new package if it is a copy.
func (c *nodeCopies) mark(tn *types.TypeName) {
	if c != nil && c.types[tn.Pos()] {
		copiedTypes.Store(tn, true)
	}
}

// nodeCopy makes the copy of one package.
type nodeCopy struct {
	fset  *token.FileSet
	from  *types.Package // as its own files declare it
	info  *types.Info
	files []*ast.File
	// funcs has the declaration of each function and method.
	funcs  map[*types.Func]*ast.FuncDecl
	marked map[*types.TypeName]*ast.StructType
	// objs are the types and the functions that the copy has, and decls their declarations.
	objs map[types.Object]bool
	why  string
	// parens are the parentheses of keepEnds.
	parens map[*ast.ParenExpr]bool
	// below are the packages whose nodes the types of this one have in them, if it has no marked
	// type: then marked are these types (carriers).
	below []*nodeCopy
}

// carriers sets marked for a package with no marked type: its struct types that have a node of a
// package of below in them, or a type that has one. The copy of such a package is the one of a
// package with nodes, and its code then has the nodes of below, which copyNodes copies next
// (#1902). It tells if there is one.
func (c *nodeCopy) carriers() bool {
	structs := map[*types.TypeName]*ast.StructType{}
	for _, f := range c.files {
		ast.Inspect(f, func(n ast.Node) bool {
			if ts, ok := n.(*ast.TypeSpec); ok {
				tn, _ := c.info.Defs[ts.Name].(*types.TypeName)
				if st, ok := ts.Type.(*ast.StructType); ok && tn != nil && tn.Parent() == c.from.Scope() {
					structs[tn] = st
				}
			}
			return true
		})
	}
	c.marked = map[*types.TypeName]*ast.StructType{}
	for changed := true; changed; {
		changed = false
		for tn, st := range structs {
			if c.marked[tn] != nil {
				continue
			}
			writtenTypes(tn.Type().Underlying(), func(n *types.Named) {
				if c.marked[tn] == nil && c.hasNode(n.Obj()) {
					c.marked[tn], changed = st, true
				}
			})
		}
	}
	return len(c.marked) > 0
}

// needed tells if the importer with the types of info needs the copy of a package with carriers. It
// does for generic code, and if it has the nodes of a package of below itself. A struct of a package
// in the middle is no reason, unless that package needs a copy. Else its calls run in the state of the
// package (packagestate.go), and it keeps the contracts that are proved there.
func (c *nodeCopy) needed(info *types.Info) bool {
	for _, o := range info.Uses {
		fn, ok := o.(*types.Func)
		if ok && fn.Pkg() != nil && fn.Pkg().Path() == c.from.Path() && sigTypeParams(fn.Origin().Signature()).Len() > 0 {
			return true
		}
	}
	found := false
	for _, tv := range info.Types {
		if tv.Type != nil && !found {
			writtenTypes(tv.Type, func(n *types.Named) {
				found = found || c.isMarked(n.Obj()) && n.TypeArgs().Len() > 0 ||
					slices.ContainsFunc(c.below, func(b *nodeCopy) bool { return len(b.below) == 0 && b.isMarked(n.Obj()) })
			})
		}
	}
	return found || slices.ContainsFunc(c.below, func(b *nodeCopy) bool { return len(b.below) > 0 && b.needed(info) })
}

// hasNode is isMarked, also for the nodes of the packages of below.
func (c *nodeCopy) hasNode(tn *types.TypeName) bool {
	return c.isMarked(tn) || slices.ContainsFunc(c.below, func(b *nodeCopy) bool { return b.hasNode(tn) })
}

// fail sets the reason.
func (c *nodeCopy) fail(format string, args ...any) {
	if c.why == "" {
		c.why = fmt.Sprintf(format, args...)
	}
}

// prefix starts the name of each copied declaration.
func (c *nodeCopy) prefix() string { return c.from.Name() + "_" }

// writtenTypes calls visit for each named type that the type ty says, and not for those in the
// declaration of a named type.
func writtenTypes(ty types.Type, visit func(*types.Named)) {
	tuple := func(l *types.Tuple) {
		for v := range l.Variables() {
			writtenTypes(v.Type(), visit)
		}
	}
	switch ty := types.Unalias(ty).(type) {
	case *types.Named:
		visit(ty)
		for a := range ty.TypeArgs().Types() {
			writtenTypes(a, visit)
		}
	case *types.Map:
		writtenTypes(ty.Key(), visit)
		writtenTypes(ty.Elem(), visit)
	case interface{ Elem() types.Type }: // a pointer, a slice, an array or a channel
		writtenTypes(ty.Elem(), visit)
	case *types.Struct:
		for f := range ty.Fields() {
			writtenTypes(f.Type(), visit)
		}
	case *types.Tuple:
		tuple(ty)
	case *types.Signature:
		tuple(ty.Params())
		tuple(ty.Results())
	case *types.Interface:
		for m := range ty.ExplicitMethods() {
			writtenTypes(m.Type(), visit)
		}
		for e := range ty.EmbeddedTypes() {
			writtenTypes(e, visit)
		}
	case *types.Union:
		for t := range ty.Terms() {
			writtenTypes(t.Type(), visit)
		}
	}
}

// uses tells if an expression in root has a type that names a marked type of the package, with
// the types of info.
func (c *nodeCopy) uses(root ast.Node, info *types.Info) (found bool) {
	ast.Inspect(root, func(n ast.Node) bool {
		if e, ok := n.(ast.Expr); ok && !found {
			ty := info.TypeOf(e)
			if ty == nil {
				return true
			}
			writtenTypes(ty, func(n *types.Named) {
				found = found || c.hasNode(n.Obj())
			})
		}
		return !found
	})
	return found
}

// isMarked tells if tn is a marked type of the package, as its files or an importer have it.
func (c *nodeCopy) isMarked(tn *types.TypeName) bool {
	if tn.Pkg() == nil || tn.Pkg().Path() != c.from.Path() || tn.Parent() != tn.Pkg().Scope() {
		return false
	}
	own, _ := c.from.Scope().Lookup(tn.Name()).(*types.TypeName)
	return own != nil && c.marked[own] != nil
}

// collect finds the declarations to copy for the functions of the package that the importer
// names.
func (c *nodeCopy) collect(named []*types.Func) {
	for _, f := range c.files {
		if f.GoVersion != "" {
			c.fail("a file of it has a Go version of its own")
		}
		for _, d := range f.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok {
				if fn, ok := c.info.Defs[fd.Name].(*types.Func); ok {
					c.funcs[fn] = fd
				}
			}
		}
	}
	for _, name := range c.from.Scope().Names() {
		tn, ok := c.from.Scope().Lookup(name).(*types.TypeName)
		if !ok || c.marked[tn] != nil {
			continue
		}
		typesIn(tn.Type(), func(ty types.Type) {
			writtenTypes(ty, func(n *types.Named) {
				if c.hasNode(n.Obj()) {
					c.fail("its type %s has the node %s in it", name, n.Obj().Name())
				}
			})
		})
	}
	// Another function of the package can write a node that a variable of it has, and a caller
	// can give the importer the same node.
	c.variables(c.from, "its package-level variable ")
	for tn := range c.marked {
		if m, _, _ := types.LookupFieldOrMethod(types.NewPointer(tn.Type()), true, c.from, "Error"); m != nil {
			c.fail("the node %s has an Error method", tn.Name())
		}
	}
	var todo []*types.Func
	add := func(fn *types.Func) {
		if fn = fn.Origin(); !c.objs[fn] {
			c.objs[fn] = true
			todo = append(todo, fn)
		}
	}
	for _, tn := range slices.SortedFunc(maps.Keys(c.marked), func(a, b *types.TypeName) int { return int(a.Pos() - b.Pos()) }) {
		c.objs[tn] = true
		c.declaration(c.marked[tn], "the type "+tn.Name(), add)
		for m := range tn.Type().(*types.Named).Methods() {
			add(m)
		}
	}
	for _, fn := range named {
		if fd := c.funcs[fn]; fd != nil && c.uses(fd, c.info) {
			add(fn)
		}
	}
	for len(todo) > 0 {
		fn := todo[0]
		todo = todo[1:]
		fd := c.funcs[fn]
		if fd == nil || fd.Body == nil {
			c.fail("the function %s has no body", fn.Name())
			return
		}
		c.declaration(fd, "the function "+fn.Name(), add)
	}
}

// variables fails if a package-level variable of p can have a node in it.
func (c *nodeCopy) variables(p *types.Package, what string) {
	if name := nodeVariable(p, c.hasNode); name != "" {
		c.fail("%s%s can have a node in it", what, name)
	}
}

// nodeVariable gives a package-level variable of p that can have a node in it: a pointer to a
// type that is marked, or an any, an interface, a function or an unsafe.Pointer, which can hide
// one. It is "" if there is none.
func nodeVariable(p *types.Package, marked func(*types.TypeName) bool) string {
	for _, name := range p.Scope().Names() {
		v, ok := p.Scope().Lookup(name).(*types.Var)
		if !ok {
			continue
		}
		found := false
		typesIn(v.Type(), func(ty types.Type) {
			_, isFunc := ty.Underlying().(*types.Signature)
			b, isBasic := ty.Underlying().(*types.Basic)
			found = found || isFunc || types.IsInterface(ty) && !isError(ty) || isBasic && b.Kind() == types.UnsafePointer
			writtenTypes(ty, func(n *types.Named) { found = found || marked(n.Obj()) })
		})
		if found {
			return name
		}
	}
	return ""
}

// conversions fails for a conversion of a pointer to a node, or to one: then the node has
// another name (heapconvert.go).
func (c *nodeCopy) conversions(root ast.Node, info *types.Info) {
	has := func(ty types.Type) (found bool) {
		if ty == nil {
			return false
		}
		if p, ok := types.Unalias(ty).(*types.TypeParam); ok {
			ty = p.Constraint().Underlying()
		}
		writtenTypes(ty, func(n *types.Named) { found = found || c.hasNode(n.Obj()) })
		return found
	}
	ast.Inspect(root, func(n ast.Node) bool {
		if e, ok := n.(*ast.CallExpr); ok && len(e.Args) == 1 && info.Types[ast.Unparen(e.Fun)].IsType() &&
			(has(info.TypeOf(e)) || has(info.TypeOf(e.Args[0]))) {
			c.fail("line %d converts a pointer to a node", c.fset.Position(e.Pos()).Line)
		}
		return true
	})
}

// declaration looks at the names in the declaration n of what, and calls add for each function
// that the copy needs.
func (c *nodeCopy) declaration(n ast.Node, what string, add func(*types.Func)) {
	c.conversions(n, c.info)
	ast.Inspect(n, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		switch o := c.info.Uses[id].(type) {
		case nil:
		case *types.PkgName:
			if p := o.Imported().Path(); p == "reflect" || p == "runtime" || p == "unsafe" {
				c.fail("%s uses %s", what, p)
			}
		case *types.Func:
			if o.Pkg() == c.from && o.Origin().Parent() == c.from.Scope() {
				if fd := c.funcs[o.Origin()]; fd == nil || !c.uses(fd, c.info) {
					c.fail("%s uses the function %s, which has no node", what, o.Name())
					return true
				}
				add(o)
			}
		case *types.TypeName:
			if o.Parent() == c.from.Scope() && c.marked[o] == nil && !c.plainType(o) {
				c.fail("%s uses the type %s, which is not //lean:heap", what, o.Name())
			}
		default:
			if o.Parent() == c.from.Scope() {
				c.fail("%s uses %s", what, o.Name())
			}
		}
		return true
	})
}

// plainType adds the type o with no node in it to the copy, if this is the copy of a package with
// carriers, o is a function type with no methods, and its declaration names no other type of the
// package: type EvictCallback[K comparable, V any] func(key K, value V). Such a type has no value
// that an interface shows, and the type check finds each value that comes from other code.
func (c *nodeCopy) plainType(o *types.TypeName) bool {
	n, ok := o.Type().(*types.Named)
	if c.objs[o] || !ok || len(c.below) == 0 || n.NumMethods() > 0 {
		return c.objs[o]
	}
	if _, ok := n.Underlying().(*types.Signature); !ok {
		return false
	}
	plain := true
	writtenTypes(n.Underlying(), func(n *types.Named) { plain = plain && n.Obj().Pkg() != c.from })
	c.objs[o] = plain
	return plain
}

// copiedName finds the names in a contract, each with the character before it.
var copiedName = regexp.MustCompile(`(?:^|[^\pL\pN_])([\pL_][\pL\pN_]*)`)

// file gives the file of the copy for the file f of the package, for an importer with the
// package name and the names in scope. It is nil if the copy has nothing of f. It changes the
// names in the syntax tree of f.
func (c *nodeCopy) file(f *ast.File, name string, scope *types.Scope) *ast.File {
	var decls []ast.Decl
	for _, d := range f.Decls {
		switch d := d.(type) {
		case *ast.FuncDecl:
			if c.objs[c.info.Defs[d.Name]] {
				decls = append(decls, d)
			}
		case *ast.GenDecl:
			g := *d
			g.Specs = nil
			for _, s := range d.Specs {
				if ts, ok := s.(*ast.TypeSpec); ok && c.objs[c.info.Defs[ts.Name]] {
					if ts.Doc == nil && len(d.Specs) == 1 {
						ts.Doc = d.Doc
					}
					g.Specs = append(g.Specs, ts)
				}
			}
			if g.Specs != nil {
				decls = append(decls, &g)
			}
		}
	}
	if len(decls) == 0 {
		return nil
	}
	var comments []*ast.CommentGroup
	for _, g := range f.Comments {
		if !slices.ContainsFunc(decls, func(d ast.Decl) bool {
			from := d.Pos()
			switch d := d.(type) {
			case *ast.FuncDecl:
				if d.Doc != nil {
					from = d.Doc.Pos()
				}
			case *ast.GenDecl:
				if d.Doc != nil {
					from = d.Doc.Pos()
				}
			}
			return from <= g.Pos() && g.End() <= d.End()
		}) {
			continue
		}
		comments = append(comments, g)
		for _, l := range g.List {
			c.contract(l, scope)
		}
	}
	for _, d := range decls {
		keep := c.keepEnds(d)
		ast.Inspect(d, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.StructType:
				c.embedded(c.info.TypeOf(n))
			case *ast.Ident:
				o := c.info.Uses[n]
				if o == nil {
					o = c.info.Defs[n]
				}
				if fn, ok := o.(*types.Func); ok {
					o = fn.Origin()
				}
				if o != nil && c.objs[o] && o.Parent() == c.from.Scope() {
					n.Name = c.prefix() + n.Name
				}
			}
			return true
		})
		keep()
	}
	out := *f
	out.Name = &ast.Ident{NamePos: f.Name.NamePos, Name: name}
	out.Doc, out.Scope, out.Unresolved = nil, nil, nil
	out.Comments = comments
	out.Decls = nil
	for _, d := range f.Decls {
		if g, ok := d.(*ast.GenDecl); ok && g.Tok == token.IMPORT {
			out.Decls = append(out.Decls, g)
		}
	}
	out.Decls = append(out.Decls, decls...)
	return &out
}

// embedded fails for a struct that embeds a copied type: the name of the field is that of the
// type.
func (c *nodeCopy) embedded(ty types.Type) {
	st, ok := ty.(*types.Struct)
	if !ok {
		return
	}
	for f := range st.Fields() {
		if f.Embedded() {
			ty := f.Type()
			if p, ok := ty.Underlying().(*types.Pointer); ok {
				ty = p.Elem()
			}
			if n, ok := types.Unalias(ty).(*types.Named); ok && c.isMarked(n.Obj()) {
				c.fail("a struct embeds the node %s", n.Obj().Name())
			}
		}
	}
}

// contract looks at the //lean: line l of a copied declaration. The importer reads its names in
// its own package.
func (c *nodeCopy) contract(l *ast.Comment, scope *types.Scope) {
	kind, text, ok := cutDirective(l)
	if !ok {
		return
	}
	switch kind {
	case "requires", "ensures", "invariant", "decreases", "may_panic", "heap":
	default:
		c.fail("it has a //lean:%s", kind)
		return
	}
	for _, m := range copiedName.FindAllStringSubmatchIndex(text, -1) {
		if m[2] > 0 && text[m[2]-1] == '.' {
			continue
		}
		name := text[m[2]:m[3]]
		if o := scope.Lookup(name); c.from.Scope().Lookup(name) != nil || o != nil && c.fset.Position(o.Pos()).Filename != builtinsFile {
			c.fail("a contract has the name %s, which a package declares", name)
		}
	}
}

// copyNodes copies the nodes of the other packages of the module that the package uses. check
// type-checks files, and load reads the files of a package. It gives the package as it was if
// there is nothing to copy.
func copyNodes(fset *token.FileSet, pkg *types.Package, info *types.Info, files []*ast.File, opts *Options, check func(path string, files []*ast.File) (*types.Package, *types.Info, error)) (*types.Package, *types.Info, []*ast.File, *nodeCopies) {
	out := &nodeCopies{types: map[token.Pos]bool{}, why: map[string]string{}, through: map[string]string{}}
	// The checks of the packages that import the checked one look for the real nodes.
	if opts.source || opts.noCopies || opts.looks.off {
		return pkg, info, files, out
	}
	done := map[string]bool{pkg.Path(): true}
	for {
		// A package comes before the ones that it imports: its copy can have their nodes.
		c := nextCopy(fset, pkg, opts, check, done)
		if c == nil {
			break
		}
		p := c.from
		used := false
		for _, f := range files {
			for _, d := range f.Decls {
				if fd, ok := d.(*ast.FuncDecl); ok && docHas(fd.Doc, "//lean:trusted") {
					continue
				}
				used = used || c.uses(d, info)
			}
		}
		if !used || len(c.below) > 0 && !c.needed(info) {
			continue
		}
		npkg, ninfo, nfiles := c.into(pkg, info, files, check)
		if c.why != "" {
			out.why[p.Path()] = c.why
			for _, b := range c.below {
				if q := b.from.Path(); out.why[q] == "" {
					out.why[q] = "the package " + p.Path() + " has them in its types, and " + c.why
					out.through[q] = "; go2lean cannot copy the types of " + p.Path() + " with these nodes into this package: " + c.why
				}
			}
			continue
		}
		if out.before == nil {
			out.before = []*types.Package{pkg}
		}
		out.before = append(out.before, c.from)
		pkg, info, files = npkg, ninfo, nfiles
		out.from = append(out.from, p.Path())
		for tn := range c.marked {
			if len(c.below) > 0 {
				out.carriers = append(out.carriers, c.prefix()+tn.Name())
			}
			out.types[tn.Pos()] = true
		}
	}
	return pkg, info, files, out
}

// nextCopy gives the next package to copy the nodes of for pkg, or nil: one that pkg imports, that
// is not done, and that no other one of these imports.
func nextCopy(fset *token.FileSet, pkg *types.Package, opts *Options, check func(path string, files []*ast.File) (*types.Package, *types.Info, error), done map[string]bool) *nodeCopy {
	var paths []string
	for _, p := range pkg.Imports() {
		if !done[p.Path()] && !isStdPath(p.Path()) && opts.goPackages != nil && opts.modules[p.Path()] == opts.modules[opts.sourcePkgPath] {
			paths = append(paths, p.Path())
		}
	}
	slices.SortFunc(paths, func(a, b string) int {
		switch {
		case reachesPackage(opts, a, b):
			return -1
		case reachesPackage(opts, b, a):
			return 1
		}
		return 0
	})
	// The order above is not one for two packages with no import between them.
	for len(paths) > 0 {
		i := slices.IndexFunc(paths, func(p string) bool {
			return !slices.ContainsFunc(paths, func(q string) bool { return q != p && reachesPackage(opts, q, p) })
		})
		path := paths[max(i, 0)]
		paths = slices.Delete(paths, max(i, 0), max(i, 0)+1)
		done[path] = true
		if c := loadCopy(fset, path, opts, check); c != nil {
			return c
		}
	}
	return nil
}

// reachesPackage tells if the package a imports b, itself or through another one.
func reachesPackage(opts *Options, a, b string) bool {
	seen := map[string]bool{}
	var visit func(string) bool
	visit = func(p string) bool {
		if seen[p] {
			return false
		}
		seen[p] = true
		return slices.ContainsFunc(opts.goPackages[p].Imports, func(q string) bool { return q == b || visit(q) })
	}
	return visit(a)
}

// loadCopy is loadNodes, also for a package with no marked type that has the nodes of another one of
// the module in its types.
func loadCopy(fset *token.FileSet, path string, opts *Options, check func(path string, files []*ast.File) (*types.Package, *types.Info, error)) *nodeCopy {
	if c := loadNodes(fset, path, opts, check); c != nil {
		return c
	}
	var below []*nodeCopy
	for _, p := range opts.goPackages[path].Imports {
		if !isStdPath(p) && opts.modules[p] == opts.modules[opts.sourcePkgPath] {
			if b := loadCopy(fset, p, opts, check); b != nil {
				below = append(below, b)
			}
		}
	}
	if len(below) == 0 {
		return nil
	}
	c := readCopy(fset, path, opts, check)
	if c == nil {
		return nil
	}
	c.below = below
	if !c.carriers() {
		return nil
	}
	return c
}

// loadNodes reads and type-checks the package, if it has a marked type.
func loadNodes(fset *token.FileSet, path string, opts *Options, check func(path string, files []*ast.File) (*types.Package, *types.Info, error)) *nodeCopy {
	srcs, err := opts.readPackage(path)
	if err != nil || !slices.ContainsFunc(slices.Collect(maps.Values(srcs)), func(b []byte) bool { return bytes.Contains(b, []byte("//lean:heap")) }) {
		return nil
	}
	c := readCopy(fset, path, opts, check)
	if c == nil {
		return nil
	}
	if c.marked = markedStructs(c.info, c.files); len(c.marked) == 0 {
		return nil
	}
	return c
}

// readCopy reads and type-checks the package.
func readCopy(fset *token.FileSet, path string, opts *Options, check func(path string, files []*ast.File) (*types.Package, *types.Info, error)) *nodeCopy {
	srcs, err := opts.readPackage(path)
	if err != nil {
		return nil
	}
	c := &nodeCopy{fset: fset, funcs: map[*types.Func]*ast.FuncDecl{}, objs: map[types.Object]bool{}, parens: map[*ast.ParenExpr]bool{}}
	for _, n := range slices.Sorted(maps.Keys(srcs)) {
		f, err := parser.ParseFile(fset, n, noLineDirectives(srcs[n]), parser.ParseComments)
		if err != nil {
			return nil
		}
		c.files = append(c.files, f)
	}
	if c.from, c.info, err = check(path, c.files); err != nil {
		return nil
	}
	return c
}

// into gives the package pkg with the copy, or sets why.
func (c *nodeCopy) into(pkg *types.Package, info *types.Info, files []*ast.File, check func(path string, files []*ast.File) (*types.Package, *types.Info, error)) (*types.Package, *types.Info, []*ast.File) {
	var named []*types.Func
	for _, o := range info.Uses {
		if fn, ok := o.(*types.Func); ok && fn.Pkg() != nil && fn.Pkg().Path() == c.from.Path() && fn.Origin().Parent() == fn.Pkg().Scope() {
			own, _ := c.from.Scope().Lookup(fn.Name()).(*types.Func)
			if own != nil {
				named = append(named, own)
			}
		}
	}
	slices.SortFunc(named, func(a, b *types.Func) int { return int(a.Pos() - b.Pos()) })
	c.variables(pkg, "the package-level variable ")
	for _, f := range files {
		c.conversions(f, info)
	}
	c.collect(named)
	if c.why != "" {
		return nil, nil, nil
	}
	out := slices.Clone(files)
	for _, f := range c.files {
		if n := c.file(f, pkg.Name(), pkg.Scope()); n != nil {
			out = append(out, n)
		}
	}
	made, undo := c.rename(info, files)
	var npkg *types.Package
	var ninfo *types.Info
	if c.why == "" {
		var err error
		if npkg, ninfo, err = check(pkg.Path(), out); err != nil {
			if te, ok := err.(types.Error); ok {
				err = fmt.Errorf("line %d: %s", c.fset.Position(te.Pos).Line, te.Msg)
			}
			c.fail("the code with the copy does not type-check: %v", err)
		} else {
			c.same(files, info, ninfo, npkg, made)
			c.same(out[len(files):], c.info, ninfo, npkg, nil)
		}
	}
	if c.why != "" {
		undo()
	}
	return npkg, ninfo, out
}

// keepEnds gives a function that runs after the names in root changed. A new name is longer, and
// go/types starts the scope of a parameter at the end of the signature, and of a variable at the
// end of its declaration. With a later end, a name in a contract can mean another declaration
// (#1892). So each signature and declaration that ends with a type gets its end back. The
// function gives one that takes the change back.
func (c *nodeCopy) keepEnds(root ast.Node) (after func() (undo func())) {
	type end struct {
		n   ast.Node
		end token.Pos
	}
	var ends []end
	ast.Inspect(root, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncType:
			if n.Results != nil && !n.Results.Closing.IsValid() {
				ends = append(ends, end{n, n.End()})
			}
		case *ast.ValueSpec:
			if n.Type != nil && len(n.Values) == 0 {
				ends = append(ends, end{n, n.End()})
			}
		}
		return true
	})
	return func() func() {
		var old []func()
		for _, e := range ends {
			if e.n.End() == e.end {
				continue
			}
			switch n := e.n.(type) {
			case *ast.FuncType: // func F() (*T)
				n.Results.Opening, n.Results.Closing = n.Results.Pos(), e.end-1
				old = append(old, func() { n.Results.Opening, n.Results.Closing = token.NoPos, token.NoPos })
			case *ast.ValueSpec: // var x (*T)
				ty := n.Type
				p := &ast.ParenExpr{Lparen: ty.Pos(), X: ty, Rparen: e.end - 1}
				c.parens[p] = true
				n.Type = p
				old = append(old, func() { n.Type = ty })
			}
		}
		return func() {
			for _, f := range old {
				f()
			}
		}
	}
}

// otherName gives a name in the contract e that means another declaration at pos in the package
// pkg than it did before the copy, or "". keepEnds keeps the scopes, and this is to be sure.
func (c *nodeCopies) otherName(pkg *types.Package, e ast.Expr, pos token.Pos) (name string) {
	if c == nil {
		return ""
	}
	at := func(p *types.Package, name string) types.Object {
		s := p.Scope().Innermost(pos)
		if s == nil {
			return nil
		}
		_, o := s.LookupParent(name, pos)
		return o
	}
	for _, p := range c.before {
		if p.Scope().Innermost(pos) == nil {
			continue
		}
		ast.Inspect(e, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.SelectorExpr:
				name = cmp.Or(name, c.otherName(pkg, n.X, pos))
				return false
			case *ast.Ident:
				a, b := at(p, n.Name), at(pkg, n.Name)
				switch {
				case b != nil && b.Parent() != types.Universe && !b.Pos().IsValid():
					// A name of a result, which the contracts add to the new package.
				case (a == nil) != (b == nil), a != nil && a != b && (a.Pos() != b.Pos() || !a.Pos().IsValid()):
					name = cmp.Or(name, n.Name)
				}
			}
			return true
		})
		break
	}
	return name
}

// rename names the copies in the files of the importer. It gives the new names, and the
// function that takes the change back.
func (c *nodeCopy) rename(info *types.Info, files []*ast.File) (made map[*ast.Ident]bool, undo func()) {
	made = map[*ast.Ident]bool{}
	var old []func()
	for _, f := range files {
		var stack []ast.Node
		var edits []func()
		ast.Inspect(f, func(n ast.Node) bool {
			if n == nil {
				stack = stack[:len(stack)-1]
				return true
			}
			stack = append(stack, n)
			switch n := n.(type) {
			case *ast.StructType:
				c.embedded(info.TypeOf(n))
			case *ast.SelectorExpr:
				x, _ := n.X.(*ast.Ident)
				p, _ := info.Uses[x].(*types.PkgName)
				if p == nil || p.Imported().Path() != c.from.Path() || !c.objs[c.from.Scope().Lookup(n.Sel.Name)] {
					break
				}
				parent := stack[len(stack)-2]
				id := &ast.Ident{NamePos: n.Pos(), Name: c.prefix() + n.Sel.Name}
				made[id] = true
				edits = append(edits, func() { replaceExpr(parent, n, id) })
				old = append(old, func() { replaceExpr(parent, id, n) })
			}
			return true
		})
		keep := c.keepEnds(f)
		for _, e := range edits {
			e()
		}
		old = append(old, keep())
	}
	return made, func() {
		for _, f := range slices.Backward(old) {
			f()
		}
	}
}

// same fails if a name or an expression in the files means something else in the new package
// npkg, which has the types of ninfo, than it did with the types of info. made are the names
// that rename made.
func (c *nodeCopy) same(files []*ast.File, info, ninfo *types.Info, npkg *types.Package, made map[*ast.Ident]bool) {
	str := func(ty types.Type) string {
		return strings.ReplaceAll(types.TypeString(ty, nil), npkg.Path()+"."+c.prefix(), c.from.Path()+".")
	}
	sameType := func(a, b types.Type) bool {
		return a == nil && b == nil || a != nil && b != nil && types.TypeString(a, nil) == str(b)
	}
	path := func(o types.Object) string {
		if o.Pkg() == nil {
			return ""
		}
		return o.Pkg().Path()
	}
	inCopy := func(p token.Pos) bool {
		return slices.ContainsFunc(c.files, func(f *ast.File) bool { return f.FileStart <= p && p <= f.FileEnd })
	}
	sameObj := func(a, b types.Object) bool {
		switch {
		case a == nil || b == nil:
			return a == nil && b == nil
		case a.Parent() == types.Universe || b.Parent() == types.Universe:
			return a == b
		case fmt.Sprintf("%T", a) != fmt.Sprintf("%T", b):
			return false
		case path(a) == c.from.Path() && inCopy(b.Pos()):
			name := b.Name()
			if b.Parent() == npkg.Scope() {
				name = strings.TrimPrefix(name, c.prefix())
			}
			return a.Name() == name && sameType(a.Type(), b.Type()) && (a.Pkg() != c.from || a.Pos() == b.Pos())
		}
		if a, ok := a.(*types.PkgName); ok {
			return a.Imported().Path() == b.(*types.PkgName).Imported().Path()
		}
		return a.Name() == b.Name() && path(a) == path(b) && a.Pos() == b.Pos()
	}
	for _, f := range files {
		ast.Inspect(f, func(n ast.Node) bool {
			if c.why != "" {
				return false
			}
			fail := func(what string) {
				c.fail("%s in line %d means something else with the copy", what, c.fset.Position(n.Pos()).Line)
			}
			switch n := n.(type) {
			case *ast.ImportSpec:
				return false
			case *ast.Ident:
				if made[n] {
					if o := ninfo.Uses[n]; o == nil || o.Parent() != npkg.Scope() || !inCopy(o.Pos()) {
						fail(n.Name)
					}
					return true
				}
				if !sameObj(info.Uses[n], ninfo.Uses[n]) {
					fail(n.Name)
				}
			case *ast.SelectorExpr:
				a, b := info.Selections[n], ninfo.Selections[n]
				if (a == nil) != (b == nil) || a != nil && (a.Kind() != b.Kind() || a.Indirect() != b.Indirect() || !slices.Equal(a.Index(), b.Index())) {
					fail(n.Sel.Name)
				}
			}
			if p, ok := n.(*ast.ParenExpr); ok && c.parens[p] {
				return true
			}
			if e, ok := n.(ast.Expr); ok {
				a, b := info.Types[e], ninfo.Types[e]
				if !sameType(a.Type, b.Type) || (a.Value == nil) != (b.Value == nil) || a.Value != nil && a.Value.ExactString() != b.Value.ExactString() {
					fail("an expression")
				}
			}
			return true
		})
	}
}

// nodeWorld is what checkNodeCopies has to know of a package of the program.
type nodeWorld struct {
	pkg *types.Package // as its own files declare it, with all its variables
	// trusted: it has a //lean:trusted function, or one with no body.
	trusted bool
	// types are the types of other packages that its code names, or that an expression in it
	// has, by typeKey.
	types map[string]bool
}

// nodeWorldOf gives the nodeWorld of the package of t.
func (t *translator) nodeWorldOf() *nodeWorld {
	w := &nodeWorld{pkg: t.pkg, types: map[string]bool{}}
	for _, f := range t.files {
		for _, d := range f.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && t.fset.Position(f.Pos()).Filename != builtinsFile {
				w.trusted = w.trusted || fd.Body == nil || docHas(fd.Doc, "//lean:trusted")
			}
		}
	}
	for _, tv := range t.info.Types {
		if tv.Type != nil {
			writtenTypes(tv.Type, func(n *types.Named) {
				if p := n.Obj().Pkg(); p != nil && p != t.pkg && !isStdPath(p.Path()) {
					w.types[typeKey(n.Obj())] = true
				}
			})
		}
	}
	return w
}

// runsIn tells if the code of the package names a function that runs in a state with a part of the
// package owner. Without one, a node of this package cannot be in a store of that one: the functions
// of owner that the code needs are in the copy.
func (t *translator) runsIn(owner string) bool {
	states := map[string]bool{}
	for _, o := range t.info.Uses {
		fn, ok := o.(*types.Func)
		if !ok || fn.Pkg() == nil || !t.isDep(fn.Pkg()) {
			continue
		}
		m := t.depModelOfPkg(fn.Pkg())
		if m.err != nil {
			if fn.Pkg().Path() == owner {
				return true
			}
			continue
		}
		if !m.heap[funcKey(fn.Origin())] {
			continue
		}
		if fn.Pkg().Path() == owner {
			return true
		}
		if !states[fn.Pkg().Path()] {
			states[fn.Pkg().Path()] = true
			for slot := range m.slots {
				if slot.path == owner {
					return true
				}
			}
		}
	}
	return false
}

// checkNodeCopies rejects the package if other code can write the nodes of a copy in its model,
// or in the model of a package that it imports:
//
//   - a second package with a copy: a caller can give the two the same node;
//   - a package that only a trusted function calls, and that has the node in a variable, or
//     writes it. The model has nothing of that package.
//
// The package with the copy and the one of the nodes have no variable with a node (collect).
func (t *translator) checkNodeCopies() {
	owners := map[string]string{} // the package with the copy, for each package of nodes
	var others [][2]string        // a second copy that the code of this package cannot reach, and its nodes
	reject := func(what, msg, fix string) {
		t.unsupportedFix(t.files[0].Name, what, msg+" (issue #1850)", fix)
	}
	add := func(owner string, from []string) {
		for _, path := range from {
			if o := owners[path]; o == t.pkg.Path() && owner != o && !t.runsIn(owner) {
				// The package in the middle has a copy for its own functions (#1902).
				others = append(others, [2]string{owner, path})
				continue
			} else if o != "" && o != owner {
				reject("two copies of the nodes of another package",
					"two copies of the //lean:heap nodes of "+path+": the packages "+o+" and "+owner+" each have a copy of them in the model, and in Go they can share a node"+t.copies.middle(path),
					"Use the nodes in one of the packages only.")
			}
			owners[path] = owner
		}
	}
	add(t.pkg.Path(), t.copies.from)
	for _, pkg := range t.programImports() {
		add(pkg.Path(), t.depModelOfPkg(pkg).copies)
	}
	if len(owners) == 0 {
		return
	}
	worlds := map[string]*nodeWorld{t.pkg.Path(): t.nodeWorldOf()}
	trusted := worlds[t.pkg.Path()].trusted
	nodes := map[string]map[string]bool{} // the names of the marked types, by package
	for _, pkg := range t.programImports() {
		m := t.depModelOfPkg(pkg)
		worlds[pkg.Path()] = m.world
		trusted = trusted || m.world == nil || m.world.trusted
		nodes[pkg.Path()] = m.marked
	}
	if !trusted {
		return // only code of the model runs, and values of the caller, whose effect is unknown
	}
	for _, o := range others {
		reject("a //lean:trusted function in a program with two copies of the nodes of another package",
			"a //lean:trusted function in a program where the packages "+t.pkg.Path()+" and "+o[0]+" each have a copy of the //lean:heap nodes of "+o[1]+": the function can write a node of one of them, and the model does not see it in the other",
			"Remove the //lean:trusted function, or use the nodes in one package only.")
		return
	}
	for _, from := range slices.Sorted(maps.Keys(owners)) {
		marked := func(tn *types.TypeName) bool {
			return tn.Pkg() != nil && tn.Pkg().Path() == from && nodes[from][tn.Name()]
		}
		for _, path := range slices.Sorted(maps.Keys(worlds)) {
			if path == from || path == owners[from] {
				continue
			}
			w, why := worlds[path], ""
			if len(nodes[from]) == 0 {
				why = "go2lean does not know the nodes of " + from
			} else if w == nil {
				why = "go2lean cannot read the package " + path
			} else if name := nodeVariable(w.pkg, marked); name != "" {
				why = "the package-level variable " + name + " of " + path + " can have such a node in it"
			} else {
				for name := range nodes[from] {
					if w.types[from+"."+name] {
						why = "the package " + path + " uses these nodes too"
					}
				}
			}
			if why != "" {
				reject("a //lean:trusted function in a program with a copy of the nodes of another package",
					"a //lean:trusted function in a program where "+owners[from]+" has a copy of the //lean:heap nodes of "+from+": "+why+", so the function can write a node and the model does not see it",
					"Remove the //lean:trusted function, or use the nodes in one package only.")
			}
		}
	}
}
