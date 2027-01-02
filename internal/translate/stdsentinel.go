package translate

import (
	"go/ast"
	"go/types"
	"maps"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
)

// A program that changes an error variable of the standard library (issue
// #1184).
//
// The model takes io.EOF and the other variables of stdSentinels as fixed errors
// that are not nil. They are variables, so a program can write them:
// func init() { io.EOF = nil }. Then a proof that io.EOF is not nil, or that a
// Read at the end gives an error, does not hold for Go. So in a program that
// writes one of them, a function that uses one, or that uses a function of the
// standard library that can read one, is an error of the translator.
//
// The writes that count are those of contextErrWrites, in the package and in each
// package that can be in one program with it (sharedNodes): of the module, and of
// other modules that its files import (outside.go). The
// checks of a concurrent program (contextErrChanges, httpErrChanges) have a scan
// of their own.

// stdSentinelNames gives the names of the variables of stdSentinels by the path
// of their package.
func stdSentinelNames() map[string]map[string]int {
	out := map[string]map[string]int{}
	for key := range stdSentinels {
		i := strings.LastIndex(key, ".")
		if out[key[:i]] == nil {
			out[key[:i]] = map[string]int{}
		}
		out[key[:i]][key[i+1:]] = 1
	}
	return out
}

// stdSentinelKey gives the key in stdSentinels of the variable obj, or "".
func stdSentinelKey(obj types.Object) string {
	v, ok := obj.(*types.Var)
	if !ok || v.Pkg() == nil || v.Parent() != v.Pkg().Scope() {
		return ""
	}
	key := v.Pkg().Path() + "." + v.Name()
	if _, ok := stdSentinels[key]; !ok {
		return ""
	}
	return key
}

// stdSentinelWrite says where the program writes one of these variables, or is
// "". It is computed once.
func (t *translator) stdSentinelWrite() string {
	if t.stdSentinelWrites == nil {
		where := t.findStdSentinelWrite()
		t.stdSentinelWrites = &where
	}
	return *t.stdSentinelWrites
}

func (t *translator) findStdSentinelWrite() string {
	for _, f := range t.files {
		ws := contextErrWrites(f, func(e ast.Expr) string {
			id := identOf(ast.Unparen(e))
			if id == nil {
				return ""
			}
			return stdSentinelKey(t.info.Uses[id])
		})
		if len(ws) > 0 {
			return "this package changes " + ws[0].name + " (" + t.shortPos(ws[0].at.Pos()) + ")"
		}
	}
	root := ""
	if t.opts.Dir != "" {
		root = moduleRoot(t.opts.Dir)
	}
	if root == "" {
		return ""
	}
	outside := t.outsideFiles(root)
	if outside.failed != "" {
		return "the program has " + outside.failed
	}
	writes := t.moduleSentinelWrites(root)
	if len(writes) == 0 && outside.unread == "" {
		return ""
	}
	shared := t.sharedNodes(root)
	for _, w := range writes {
		if shared[w.node] {
			return "the program can have " + w.where
		}
	}
	for _, path := range slices.Sorted(maps.Keys(outside.nodes)) {
		if n := outside.nodes[path]; n.dir == "" && !n.skip && shared[path] {
			return "the program can have the package " + path + ", which go2lean cannot read"
		}
	}
	return ""
}

// sentinelWrite is a write of a variable of stdSentinels in a file of the module,
// or of a package that these files import. node is its package (sharedNodes).
type sentinelWrite struct{ node, where string }

// moduleSentinelWrites gives these writes, computed once in a session.
func (t *translator) moduleSentinelWrites(root string) []sentinelWrite {
	sh := t.opts.shared
	if sh != nil {
		if out, ok := sh.sentinelWrites[root]; ok {
			return out
		}
	}
	var out []sentinelWrite
	names := stdSentinelNames()
	find := func(f *ast.File, add func(at ast.Expr, key string)) {
		for _, imp := range f.Imports {
			path, _ := strconv.Unquote(imp.Path.Value)
			as := filepath.Base(path)
			if imp.Name != nil {
				as = imp.Name.Name
			}
			for _, w := range contextErrWrites(f, func(e ast.Expr) string {
				id, _ := ast.Unparen(e).(*ast.Ident)
				if sel, ok := ast.Unparen(e).(*ast.SelectorExpr); ok {
					if x, ok := ast.Unparen(sel.X).(*ast.Ident); ok && x.Name == as {
						id = sel.Sel
					}
				} else if as != "." {
					return ""
				}
				if id == nil || names[path][id.Name] == 0 {
					return ""
				}
				return path + "." + id.Name
			}) {
				add(w.at, w.name)
			}
		}
	}
	files, fset := t.moduleFiles(root)
	for _, f := range files {
		find(f, func(at ast.Expr, key string) {
			pos := fset.PositionFor(at.Pos(), false)
			node := realPath(filepath.Dir(pos.Filename))
			if rel, err := filepath.Rel(root, pos.Filename); err == nil {
				pos.Filename = rel
			}
			out = append(out, sentinelWrite{node, "a file of the module that changes " + key + " (" + pos.String() + ")"})
		})
	}
	outside := t.outsideFiles(root)
	for i, f := range outside.files {
		find(f, func(_ ast.Expr, key string) {
			path := outside.pkgs[i]
			out = append(out, sentinelWrite{realPath(outside.nodes[path].dir), "the package " + path + ", which changes " + key})
		})
	}
	if sh != nil {
		if sh.sentinelWrites == nil {
			sh.sentinelWrites = map[string][]sentinelWrite{}
		}
		sh.sentinelWrites[root] = out
	}
	return out
}

// realPath gives the path of a directory with no symlinks: a package can have
// two import paths by one (issue #740).
func realPath(dir string) string {
	if abs, err := filepath.Abs(dir); err == nil {
		dir = abs
	}
	if real, err := filepath.EvalSymlinks(dir); err == nil {
		return real
	}
	return dir
}

// sharedNodes gives the packages that can be in one program with this one, as far
// as the module shows: a package of the module, or one that it imports, imports
// both, directly or not, or is one of the two. A test input that writes io.EOF
// says nothing about a package that nothing imports with it. A package is its
// directory, or its import path if go2lean cannot read it.
func (t *translator) sharedNodes(root string) map[string]bool {
	imports, importers := t.moduleGraph(root)
	return reachNodes(reachNodes(map[string]bool{realPath(t.opts.Dir): true}, importers), imports)
}

// moduleGraph gives the packages that each package of the module at root, or of another module
// that it needs, imports, and those that import it. A package is as in sharedNodes.
func (t *translator) moduleGraph(root string) (imports, importers map[string][]string) {
	outside := t.outsideFiles(root)
	key := func(path string) string {
		if n := outside.nodes[path]; n != nil && n.dir != "" {
			return realPath(n.dir)
		}
		return path
	}
	imports, importers = map[string][]string{}, map[string][]string{}
	edge := func(from, to string) {
		imports[from] = append(imports[from], to)
		importers[to] = append(importers[to], from)
	}
	files, fset := t.moduleFiles(root)
	for _, f := range files {
		dir := realPath(filepath.Dir(fset.PositionFor(f.Pos(), false).Filename))
		for _, imp := range f.Imports {
			if path, err := strconv.Unquote(imp.Path.Value); err == nil && outside.nodes[path] != nil {
				edge(dir, key(path))
			}
		}
	}
	for path, n := range outside.nodes {
		for _, imp := range n.imports {
			if outside.nodes[imp] != nil {
				edge(key(path), key(imp))
			}
		}
	}
	return imports, importers
}

// reachNodes gives the nodes of from, and those that next gives for one of them, and so on.
func reachNodes(from map[string]bool, next map[string][]string) map[string]bool {
	seen, todo := map[string]bool{}, slices.Collect(maps.Keys(from))
	for len(todo) > 0 {
		n := todo[0]
		todo = todo[1:]
		if !seen[n] {
			seen[n] = true
			todo = append(todo, next[n]...)
		}
	}
	return seen
}

// noSentinelStd is the packages of the standard library whose functions read none
// of the variables of stdSentinels, but for those that give an error. A function
// of another package can read one and give something else: os.IsNotExist compares
// with fs.ErrNotExist, and Scan of a bufio.Scanner with io.EOF.
var noSentinelStd = map[string]bool{
	"bytes": true, "cmp": true, "errors": true, "fmt": true, "html": true, "maps": true, "math": true, "math/bits": true,
	"path": true, "path/filepath": true, "slices": true, "sort": true, "strconv": true, "strings": true,
	"sync": true, "sync/atomic": true, "time": true, "unicode": true, "unicode/utf16": true, "unicode/utf8": true,
}

// readsStdSentinel tells if the result of fn, a function of the standard library,
// can depend on one of these variables: it is not of a package of noSentinelStd, or
// it gives an error. The functions of errors and fmt that the model has make an
// error, or give that of a writer.
func readsStdSentinel(fn *types.Func) bool {
	if fn.Pkg() == nil || !isStdPath(fn.Pkg().Path()) {
		return false
	}
	path := fn.Pkg().Path()
	if !noSentinelStd[path] {
		return true
	}
	if path == "errors" || path == "fmt" {
		return false
	}
	res := fn.Type().(*types.Signature).Results()
	for i := range res.Len() {
		if isError(res.At(i).Type()) {
			return true
		}
	}
	return false
}

// checkStdSentinels rejects these uses in the code of the package. The ones in
// a contract are in sentinelIn.
func (t *translator) checkStdSentinels() {
	for _, f := range t.files {
		for _, d := range f.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && docHas(fd.Doc, "//lean:trusted") {
				continue
			}
			ast.Inspect(d, func(n ast.Node) bool {
				id, ok := n.(*ast.Ident)
				if !ok {
					return true
				}
				obj := t.info.Uses[id]
				if key := stdSentinelKey(obj); key != "" {
					t.rejectStdSentinel(id, key)
				} else if fn, ok := obj.(*types.Func); ok && readsStdSentinel(fn) {
					t.rejectStdSentinel(id, "a use of "+fn.FullName())
				}
				return true
			})
		}
	}
}

const stdSentinelChanged = "an error variable of the standard library that the program can change"

// rejectStdSentinel records the error for the use at of what, if the program
// writes a variable of stdSentinels.
func (t *translator) rejectStdSentinel(at ast.Node, what string) {
	if t.opts.Lib {
		return
	}
	if where := t.stdSentinelWrite(); where != "" {
		// A contract can name a variable, or look at its name, more than once.
		pos := t.fset.Position(at.Pos())
		if slices.ContainsFunc(t.errs, func(e *Error) bool { return e.Pos == pos && e.Name == stdSentinelChanged }) {
			return
		}
		t.unsupportedFix(at, stdSentinelChanged,
			what+" in a program that can change an error variable of the standard library: "+where+". The model takes these variables as fixed errors, and a proof about them would not hold for Go (issue #1184)",
			"Do not write a variable of the standard library")
	}
}
