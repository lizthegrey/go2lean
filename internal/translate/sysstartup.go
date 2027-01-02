package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// The code that runs before a //lean:system main (issue #1424).
//
// Go gives the package-level variables their values and runs the init functions
// of the packages that main imports, and then those of main, before it calls
// main. The model of a //lean:system function starts at the function. For
// another function, a program whose init waits forever or panics never calls it,
// so a proof about it says nothing. But main is the program: if an init waits
// forever, the program is deadlocked, and main.safe says that it is not. A
// goroutine that an init starts runs beside main, and the model does not have
// it.
//
// So the start-up code of the package of a //lean:system main, and of each
// package that it imports, directly or not, must have only what ends and cannot
// panic. The rule fails closed: it is that of a String method (fmtpure.go) and
// of a direct call of one (fmtpanic.go), and the rules of startupNode for the
// code and for each function that it calls. The code can also change
// package-level variables by their names. The standard library is trusted.

// startupProblem gives the first place of the start-up code of the package that
// can wait, panic, go on forever or start a goroutine, and why, or nil.
func (t *translator) startupProblem() (at ast.Node, why string) {
	seen := map[*types.Func]bool{}
	var run func(root ast.Node)
	run = func(root ast.Node) {
		ast.Inspect(root, func(n ast.Node) bool {
			if at != nil || n == nil {
				return false
			}
			if _, ok := n.(*ast.FuncLit); ok {
				return false // only a call of it runs it, and startupNode rejects that
			}
			if w := t.startupNode(n); w != "" {
				at, why = n, w
				return false
			}
			if c, ok := n.(*ast.CallExpr); ok {
				// The body of a function that it calls has the same rules.
				if fn := t.callee(c); fn != nil && fn.Pkg() == t.pkg && !seen[fn.Origin()] {
					seen[fn.Origin()] = true
					if fd := t.declOf(fn); fd != nil && fd.Body != nil {
						run(fd.Body)
					}
				}
			}
			return at == nil
		})
	}
	for _, f := range t.files {
		for _, d := range f.Decls {
			switch d := d.(type) {
			case *ast.FuncDecl:
				if d.Recv != nil || d.Name.Name != "init" {
					continue
				}
				if d.Body == nil {
					return d, "its body is not known"
				}
				run(d.Body)
			case *ast.GenDecl:
				if d.Tok == token.VAR {
					run(d)
				}
			}
		}
	}
	return at, why
}

// startupNode gives why the node n itself is not permitted in start-up code, or
// "".
func (t *translator) startupNode(n ast.Node) string {
	switch n := n.(type) {
	case *ast.GoStmt:
		return "it starts a goroutine"
	case *ast.SendStmt:
		return "it sends on a channel"
	case *ast.SelectStmt:
		return "it has a select"
	case *ast.UnaryExpr:
		if n.Op == token.ARROW {
			return "it receives from a channel"
		}
	case *ast.BranchStmt:
		if n.Tok == token.GOTO {
			return "it has a goto, which can loop forever"
		}
	case *ast.ForStmt:
		if !t.countingLoop(n) {
			return "it has a for loop that need not end"
		}
	case *ast.RangeStmt:
		if !finiteRange(t.info.TypeOf(n.X)) {
			return "it ranges over a channel, a function or a type parameter"
		}
		for _, l := range []ast.Expr{n.Key, n.Value} {
			if l == nil || n.Tok != token.ASSIGN {
				continue
			}
			if _, ok := ast.Unparen(l).(*ast.Ident); !ok {
				return "it assigns to an element or a field"
			}
		}
	case *ast.SelectorExpr:
		// i.M of a nil interface panics, also with no call.
		if s := t.info.Selections[n]; s != nil && s.Kind() == types.MethodVal && (types.IsInterface(s.Recv()) || embedsNil(s)) {
			return "it takes a method of an interface value, which can be nil"
		}
	case *ast.IncDecStmt:
		if _, ok := ast.Unparen(n.X).(*ast.Ident); !ok {
			return "it assigns to an element or a field"
		}
	case *ast.CompositeLit:
		if m, ok := t.info.TypeOf(n).Underlying().(*types.Map); ok && opensType(m.Key(), map[types.Type]bool{}) {
			return "it makes a map with a key that can hold any value"
		}
	case *ast.CallExpr:
		return t.startupCall(n)
	}
	return t.nodePanic(n, func(ast.Expr) bool { return false })
}

// startupCall is startupNode for a call.
func (t *translator) startupCall(c *ast.CallExpr) string {
	if b, ok := t.builtinName(c); ok {
		switch b {
		case "print", "println":
			return ""
		case "append", "copy":
			// A slice can then have itself as an element, and fmt does not end.
			if s, ok := t.info.TypeOf(c.Args[0]).Underlying().(*types.Slice); !ok || holdsMemory(s.Elem(), map[types.Type]bool{}) {
				return "it calls " + b + " for elements that can hold memory"
			}
			return ""
		case "make":
			return t.startupMake(c)
		}
		return t.callPanic(c)
	}
	if t.info.Types[c.Fun].IsType() {
		if hasTypeParam(t.info.TypeOf(c), map[types.Type]bool{}) {
			return "it converts to a type parameter"
		}
	} else {
		if why := t.callImpurity(c, func(types.Object) bool { return false }); why != "" {
			return why
		}
	}
	return t.callPanic(c)
}

// maxStartupMake is the largest size in bytes of a make in start-up code: Go
// panics, or runs out of memory, for one that is too large.
const maxStartupMake = 1 << 30

// startupMake is startupNode for a make.
func (t *translator) startupMake(c *ast.CallExpr) string {
	var elems []types.Type
	switch u := t.info.TypeOf(c).Underlying().(type) {
	case *types.Slice:
		elems = []types.Type{u.Elem()}
	case *types.Chan:
		elems = []types.Type{u.Elem()}
	case *types.Map:
		elems = []types.Type{u.Key(), u.Elem()}
	default:
		return "it calls make for a type parameter"
	}
	size := int64(1)
	for _, ty := range elems {
		if hasTypeParam(ty, map[types.Type]bool{}) {
			return "it calls make for a type parameter"
		}
		n := types.SizesFor("gc", "amd64").Sizeof(ty)
		if n < 0 || n > maxStartupMake {
			return "it calls make with a size that is too large"
		}
		size += n
	}
	for _, a := range c.Args[1:] {
		if !t.constIn(a, 0, maxStartupMake/size) {
			return "it calls make with a size that is not a constant, or too large"
		}
	}
	return ""
}

// depStartup gives startupProblem of p, a package of the program, as a text, or
// "". It fails closed if go2lean cannot read or type-check the package.
func (t *translator) depStartup(p *types.Package) (why string) {
	unread := "go2lean cannot read the package " + p.Path()
	defer func() {
		if r := recover(); r != nil {
			why = unread
		}
	}()
	srcs, err := t.opts.readPackage(p.Path())
	if err != nil {
		return unread
	}
	dt, err := check(srcs, t.depOptions(p))
	if err != nil {
		return unread
	}
	// The package does not see all the types of the program.
	dt.asDep()
	if at, why := dt.startupProblem(); at != nil {
		return "in the package " + p.Path() + " (" + dt.shortPos(at.Pos()) + "), " + why
	}
	return ""
}

// checkStartup rejects entry, a //lean:system main, if the start-up code of the
// program can wait or panic.
func (t *translator) checkStartup(entry *ast.FuncDecl) {
	if t.pkg.Name() != "main" || entry.Recv != nil || entry.Name.Name != "main" {
		return
	}
	reject := func(at ast.Node, why string) {
		t.unsupportedFix(at, "a //lean:system main after start-up code that can wait, panic or start a goroutine",
			"//lean:system on main, with init functions or package-level variables that can wait, panic or start a goroutine: "+why+". Go runs them before main, and the model starts at main, so a proof would not hold for the program (issue #1424)",
			"Do this in main. Or put //lean:system on a function that main calls: its proof is about the program from that function on")
	}
	if at, why := t.startupProblem(); at != nil {
		reject(at, why)
		return
	}
	for _, p := range t.importsOf(t.pkg) {
		if why := t.depStartup(p); why != "" {
			reject(entry, why)
			return
		}
	}
}
