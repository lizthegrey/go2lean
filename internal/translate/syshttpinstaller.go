package translate

import (
	"bytes"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"text/scanner"
)

// The declaration is identified by its physical file and byte offset, even
// when the typed and module scans use different file sets or //line directives.
type httpInstaller struct {
	file   string
	offset int
	name   string
}

func httpInstallerAt(f *ast.File, id *ast.Ident, path string, fset *token.FileSet) (httpInstaller, bool) {
	if path != "log" || id.Name != "SetOutput" {
		return httpInstaller{}, false
	}
	for _, decl := range f.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Recv != nil || fn.Body == nil || fn.Type.TypeParams != nil ||
			fn.Name.Name == "init" || fn.Name.Name == "main" || fn.Name.Name == "_" {
			continue
		}
		for _, stmt := range fn.Body.List {
			expr, ok := stmt.(*ast.ExprStmt)
			if !ok {
				continue
			}
			call, ok := ast.Unparen(expr.X).(*ast.CallExpr)
			if !ok || calleeIdent(call) != id {
				continue
			}
			uses := 0
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				if ident, ok := n.(*ast.Ident); ok && ident.Name == id.Name {
					uses++
				}
				return true
			})
			pos := fset.PositionFor(fn.Name.Pos(), false)
			return httpInstaller{realPath(pos.Filename), pos.Offset, fn.Name.Name}, uses == 1 && pos.Filename != ""
		}
	}
	return httpInstaller{}, false
}

// Both the typed import scan and the module scan must use the original
// program's scope. A dependency's cached facts alone cannot show non-use.
func (t *translator) unusedHTTPInstallers() func(httpInstaller) bool {
	results := map[httpInstaller]bool{}
	return func(installer httpInstaller) bool {
		if unused, known := results[installer]; known {
			return unused
		}
		unused := t.unusedHTTPInstaller(installer)
		results[installer] = unused
		return unused
	}
}

func (t *translator) unusedHTTPInstaller(installer httpInstaller) bool {
	if t.opts.Dir == "" || filepath.Dir(installer.file) == realPath(t.opts.Dir) {
		return false
	}
	for _, flag := range splitFlags(t.opts.settings.GOFLAGS) {
		name, value, _ := strings.Cut(strings.TrimLeft(flag, "-"), "=")
		switch name {
		case "asmflags", "ldflags", "linkshared", "pkgdir", "overlay", "compiler", "toolexec":
			return false
		case "buildmode":
			if value != "default" && value != "exe" && value != "pie" {
				return false
			}
		}
	}
	root := moduleRoot(t.opts.Dir)
	if root == "" {
		return false
	}
	outside := t.outsideFiles(root)
	if outside.unread != "" {
		return false
	}
	shared := t.sharedNodes(root)
	seen := map[string]bool{}
	found := false
	check := func(path, name string) bool {
		switch {
		case strings.HasPrefix(name, ".") || strings.HasPrefix(name, "_"):
			return true
		case isProgramFile(name):
			path = realPath(path)
			if seen[path] {
				return true
			}
			seen[path] = true
			safe, declaration := unusedHTTPInstallerInGo(path, installer, t.opts.settings.CGO_ENABLED != "0")
			found = found || declaration
			return safe
		}
		switch filepath.Ext(name) {
		case ".syso", ".swig", ".swigcxx":
			return false
		case ".s", ".S", ".sx", ".h", ".hh", ".hpp", ".hxx", ".c", ".cc", ".cpp", ".cxx", ".m", ".f", ".F", ".for", ".f90":
			return unusedHTTPInstallerInNative(path, installer.name)
		default:
			return true
		}
	}
	safe := true
	complete := walkModule(root, func(path, name string) {
		if safe {
			safe = check(path, name)
		}
	})
	if !complete || !safe {
		return false
	}
	for importPath, node := range outside.nodes {
		if node.dir == "" {
			if shared[importPath] {
				return false
			}
			continue
		}
		if !shared[realPath(node.dir)] {
			continue
		}
		entries, err := os.ReadDir(node.dir)
		if err != nil {
			return false
		}
		for _, entry := range entries {
			if !entry.IsDir() && !check(filepath.Join(node.dir, entry.Name()), entry.Name()) {
				return false
			}
		}
	}
	return found
}

func unusedHTTPInstallerInGo(path string, installer httpInstaller, cgoEnabled bool) (safe, declaration bool) {
	src, err := os.ReadFile(path)
	if err != nil {
		return false, false
	}
	fset := token.NewFileSet()
	imports, err := parser.ParseFile(fset, path, src, parser.ImportsOnly)
	if err != nil {
		return false, false
	}
	for _, imp := range imports.Imports {
		importPath, _ := strconv.Unquote(imp.Path.Value)
		if importPath == "plugin" || importPath == "C" && cgoEnabled {
			return false, false
		}
	}
	name := []byte(installer.name)
	if !bytes.Contains(src, name) {
		return true, false
	}
	for _, line := range bytes.Split(src, []byte("\n")) {
		if bytes.Contains(line, []byte("//go:linkname")) && bytes.Contains(line, name) {
			return false, false
		}
	}
	f, err := parser.ParseFile(fset, path, src, parser.SkipObjectResolution)
	if err != nil {
		return false, false
	}
	var declared *ast.Ident
	if path == installer.file {
		for _, decl := range f.Decls {
			if fn, ok := decl.(*ast.FuncDecl); ok && fn.Name.Name == installer.name &&
				fset.PositionFor(fn.Name.Pos(), false).Offset == installer.offset {
				declared = fn.Name
			}
		}
	}
	safe = true
	ast.Inspect(f, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && id.Name == installer.name && id != declared {
			safe = false
		}
		return safe
	})
	return safe, declared != nil
}

func unusedHTTPInstallerInNative(path, name string) bool {
	src, err := os.ReadFile(path)
	if err != nil || bytes.Contains(src, []byte(name)) {
		return false
	}
	if filepath.Ext(path) != ".s" {
		return true // Files handled by cgo cannot introduce code without import "C".
	}
	// Go assembly substitutes whole tokens. An include can supply a token
	// from elsewhere, so allow only checked local headers and the toolchain's
	// standard/generated headers. Cgo and custom assembler flags are excluded.
	var lex scanner.Scanner
	lex.Init(bytes.NewReader(src))
	lex.Whitespace &^= 1 << '\n'
	lineStart, continued := true, false
	for tok := lex.Scan(); tok != scanner.EOF; tok = lex.Scan() {
		if tok == '\n' {
			lineStart, continued = !continued, false
			continue
		}
		if tok == '#' {
			// A hash inside a macro, including on a continuation line, can
			// synthesize an include that is absent from the literal source.
			if !lineStart || lex.Scan() != scanner.Ident {
				return false
			}
			if lex.TokenText() == "include" &&
				(lex.Scan() != scanner.String || !safeHTTPAssemblyHeader(path, name, lex.TokenText())) {
				return false
			}
		}
		lineStart, continued = false, tok == '\\'
	}
	return lex.ErrorCount == 0
}

func safeHTTPAssemblyHeader(path, name, quoted string) bool {
	header, err := strconv.Unquote(quoted)
	if err != nil || filepath.Base(header) != header || strings.HasPrefix(header, ".") ||
		strings.HasPrefix(header, "_") || filepath.Ext(header) != ".h" {
		return false
	}
	local, err := os.ReadFile(filepath.Join(filepath.Dir(path), header))
	if err == nil {
		// Local headers can introduce further unchecked includes.
		return !bytes.Contains(local, []byte(name)) && !bytes.Contains(local, []byte("#"))
	}
	return os.IsNotExist(err) && (header == "textflag.h" || header == "funcdata.h" || header == "go_asm.h")
}
