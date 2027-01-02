package translate

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"maps"
	"path/filepath"
	"slices"
	"strconv"
)

// The standard listener and logger can invoke user code through these hooks.
// The server can also call methods on a replaced writer or error variable.
var sysHTTPHooks = map[string]map[string]bool{
	"log":      {"Default": true, "SetOutput": true},
	"log/slog": {"SetDefault": true},
	"net":      {"DefaultResolver": true},
}

// http.ServeFile reads rand.Reader for the boundary of a response of several
// ranges.
var sysHTTPVars = map[string]map[string]int{
	"crypto/rand": {"Reader": 1},
	"io":          {"Discard": 1},
	"os":          {"Stdout": 1, "Stderr": 1},
	"net/http":    {"ErrBodyNotAllowed": 1, "ErrContentLength": 1, "ErrHijacked": 1},
}

type skipHTTPHook func(*ast.File, *ast.Ident, string) bool

func (t *translator) ownHTTPHook(skip skipHTTPHook) (string, ast.Node) {
	for _, f := range t.files {
		for _, imp := range f.Imports {
			path, _ := strconv.Unquote(imp.Path.Value)
			if names := sysHTTPVars[path]; len(names) != 0 {
				ws := contextErrWrites(f, func(e ast.Expr) string {
					if path == "os" {
						if ptr, ok := ast.Unparen(e).(*ast.StarExpr); ok {
							e = ptr.X
						}
						if sel, ok := ast.Unparen(e).(*ast.SelectorExpr); ok && isHTTPStream(t.info, sel.Sel) {
							return sel.Sel.Name
						}
						if id, ok := ast.Unparen(e).(*ast.Ident); ok && isHTTPStream(t.info, id) {
							return id.Name
						}
					}
					if v := t.stdVarPart(e); v != nil && v.Pkg().Path() == path && names[v.Name()] != 0 {
						return v.Name()
					}
					return ""
				})
				if len(ws) != 0 {
					return path + "." + ws[0].name, ws[0].at
				}
			}
			if names := sysHTTPHooks[path]; len(names) != 0 {
				if id := httpHookIn(f, imp, path, names, t.info, true, skip); id != nil {
					return path + "." + id.Name, id
				}
			}
		}
	}
	return "", nil
}

// The syntax fallback checks module importers that we do not type-check.
func httpHookIn(f *ast.File, imp *ast.ImportSpec, path string, names map[string]bool, info *types.Info, resolveLog bool, skip skipHTTPHook) *ast.Ident {
	as := filepath.Base(path)
	if imp.Name != nil {
		as = imp.Name.Name
	}
	if as == "_" {
		return nil
	}
	var found *ast.Ident
	var safeLog map[*ast.Ident]bool
	if path == "log" && resolveLog {
		safeLog = safeHTTPLogRefs(f, info)
	}
	ast.Inspect(f, func(n ast.Node) bool {
		if found != nil {
			return false
		}
		switch n := n.(type) {
		case *ast.SelectorExpr:
			if id, ok := n.X.(*ast.Ident); ok && id.Name == as && names[n.Sel.Name] {
				found = n.Sel
			}
		case *ast.Ident:
			if as == "." && names[n.Name] {
				found = n
			}
		}
		if safeLog[found] {
			found = nil
		}
		if found != nil && info != nil {
			obj := info.Uses[found]
			if obj == nil || obj.Pkg() == nil || obj.Pkg().Path() != path || obj.Parent() != obj.Pkg().Scope() {
				found = nil
			}
		}
		if found != nil && skip != nil && skip(f, found, path) {
			found = nil
		}
		return found == nil
	})
	return found
}

// A direct SetOutput call with a standard file still has the standard
// library's Write method. Kit uses this to direct logs to stdout.
func safeHTTPLogRefs(f *ast.File, info *types.Info) map[*ast.Ident]bool {
	files := map[string]bool{}
	for _, imp := range f.Imports {
		if path, _ := strconv.Unquote(imp.Path.Value); path == "os" {
			as := "os"
			if imp.Name != nil {
				as = imp.Name.Name
			}
			files[as] = true
		}
	}
	safe := map[*ast.Ident]bool{}
	ast.Inspect(f, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		if !ok || len(c.Args) != 1 {
			return true
		}
		id := calleeIdent(c)
		if id == nil || id.Name != "SetOutput" {
			return true
		}
		if sel, ok := ast.Unparen(c.Args[0]).(*ast.SelectorExpr); ok {
			if info != nil {
				safe[id] = isHTTPStream(info, sel.Sel)
			} else if pkg, ok := sel.X.(*ast.Ident); ok && pkg.Obj == nil && files[pkg.Name] {
				safe[id] = sel.Sel.Name == "Stdout" || sel.Sel.Name == "Stderr"
			}
		}
		return true
	})
	return safe
}

func isHTTPStream(info *types.Info, id *ast.Ident) bool {
	v, ok := info.Uses[id].(*types.Var)
	return ok && v.Pkg() != nil && v.Pkg().Path() == "os" && v.Parent() == v.Pkg().Scope() &&
		(v.Name() == "Stdout" || v.Name() == "Stderr")
}

// The checked logger uses the same environment assumptions as the HTTP server.
func (t *translator) httpEnvChanges(at ast.Node, use string) {
	if t.httpEnvChecked {
		return
	}
	t.httpEnvChecked = true
	if hook, node := t.ownHTTPHook(nil); node != nil {
		t.unsupported(node, "a use of "+hook+" that can install a callback in "+use)
		return
	}
	unused := t.unusedHTTPInstallers()
	for _, p := range t.importsOf(t.pkg) {
		facts := t.depFactsOf(p)
		if why := facts.httpEnv; why != "" {
			t.unsupported(at, use+" and "+why)
			return
		}
		for _, installer := range facts.httpInstallers {
			if !unused(installer) {
				t.unsupported(at, use+" and the package "+p.Path()+", which refers to log.SetOutput")
				return
			}
		}
	}
	for _, path := range slices.Sorted(maps.Keys(sysHTTPVars)) {
		if why := t.systemErrModuleWrite(path, sysHTTPVars[path]); why != "" {
			t.unsupported(at, use+" and "+why)
			return
		}
	}
	if why := t.httpModuleHook(unused); why != "" {
		t.unsupported(at, use+" and "+why)
	}
}

// httpModuleHook says where the program can use one of the hooks, or is "": in a
// file of the module, or in a package of another module that can be in one program
// with this one (sharedNodes, issue #1477). Many packages use log.Default, so one
// that no program has together with this one does not count.
func (t *translator) httpModuleHook(unused func(httpInstaller) bool) string {
	if t.opts.Dir == "" {
		return ""
	}
	root := moduleRoot(t.opts.Dir)
	if root == "" {
		return ""
	}
	files, fset := t.moduleFiles(root)
	for _, f := range files {
		if hook, id := httpFileHook(f, fset, unused); id != nil {
			pos := fset.Position(id.Pos())
			if rel, err := filepath.Rel(root, pos.Filename); err == nil {
				pos.Filename = rel
			}
			return "a file of the module that refers to " + hook + " (" + pos.String() + ")"
		}
	}
	outside := t.outsideFiles(root)
	var shared map[string]bool
	for i, f := range outside.files {
		hook, id := httpFileHook(f, outside.fset, unused)
		if id == nil {
			continue
		}
		if shared == nil {
			shared = t.sharedNodes(root)
		}
		if path := outside.pkgs[i]; shared[realPath(outside.nodes[path].dir)] {
			return "the package " + path + ", which can be in one program with it and which refers to " + hook
		}
	}
	return ""
}

// httpFileHook gives the hook that a file with no types uses, and its place, or nil.
func httpFileHook(f *ast.File, fset *token.FileSet, unused func(httpInstaller) bool) (string, *ast.Ident) {
	skip := func(f *ast.File, id *ast.Ident, path string) bool {
		installer, ok := httpInstallerAt(f, id, path, fset)
		return ok && unused(installer)
	}
	resolved := false
	if slices.ContainsFunc(f.Imports, func(imp *ast.ImportSpec) bool {
		path, _ := strconv.Unquote(imp.Path.Value)
		return path == "log"
	}) {
		// Resolve local shadowing before accepting os.Stdout. A
		// //line directive must not change the file we check.
		filename := fset.PositionFor(f.Pos(), false).Filename
		if parsed, err := parser.ParseFile(fset, filename, nil, 0); err == nil {
			f, resolved = parsed, true
		}
	}
	for _, imp := range f.Imports {
		path, _ := strconv.Unquote(imp.Path.Value)
		if names := sysHTTPHooks[path]; len(names) != 0 {
			if id := httpHookIn(f, imp, path, names, nil, resolved, skip); id != nil {
				return path + "." + id.Name, id
			}
		}
	}
	return "", nil
}
