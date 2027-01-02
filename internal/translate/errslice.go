package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"path/filepath"
	"slices"
	"strconv"
)

// A field of an error type that points to a slice (issue #1630), such as the
// stack of github.com/pkg/errors:
//
//	type stack []uintptr
//	type withStack struct { error; stack *stack }
//
// The model of an error has its fields as values, from the place where the
// program makes the error (Err.val). That is right for a pointer only if
// nothing writes the memory behind it after that. Any code of the package can
// reach that memory, also code with no proof. So errSliceProblem looks at all
// of the package, and accepts the type only if it sees no such write:
//
//   - The type and the fields are unexported, so another package cannot name
//     them.
//   - The name of the type occurs only as *T, for a field, a receiver or a
//     result, and as the type of a local variable of code with a proof. So no
//     variable of another type, no parameter and no container can have a T.
//   - That variable starts with new memory, or with a part of a local array,
//     which ownedArrayMove checks. The code reads and writes its elements, and
//     gives its address away one time, in a return. Nothing can use it then.
//   - Code with a *T reads the slice behind it, calls a method of it, compares
//     it with nil, or hands it on as a *T. It does not write *p or (*p)[i].
//   - No package that can be in one program with this one can reach the slice
//     from the error itself: none uses unsafe, cgo, assembly or reflect, whose
//     Value.Clear writes the slice behind an unexported field
//     (unsafeInProgram).

// errSliceType gives the type T if ty is *T for a named slice T of the package
// whose elements the model of an error has (uint64, uint and uintptr), or nil.
func (t *translator) errSliceType(ty types.Type) *types.TypeName {
	p, ok := types.Unalias(ty).(*types.Pointer)
	if !ok {
		return nil
	}
	return t.errSliceNamed(p.Elem())
}

// errSliceNamed is errSliceType for T itself.
func (t *translator) errSliceNamed(ty types.Type) *types.TypeName {
	n, ok := types.Unalias(ty).(*types.Named)
	if !ok || n.Obj().Pkg() != t.pkg || n.TypeArgs().Len() != 0 || n.Obj().Parent() != t.pkg.Scope() {
		return nil
	}
	s, ok := n.Underlying().(*types.Slice)
	if !ok {
		return nil
	}
	b, ok := types.Unalias(s.Elem()).(*types.Basic)
	if !ok || b.Kind() != types.Uint64 && b.Kind() != types.Uint && b.Kind() != types.Uintptr {
		return nil
	}
	return n.Obj()
}

// errSliceProblem tells why the field fl of an error type, a pointer to the
// slice type tn, cannot be a value in the model, or "".
func (t *translator) errSliceProblem(tn *types.TypeName, fl *types.Var) string {
	if fl.Exported() {
		return "the field is exported, so another package, or a function that uses reflect, can write the slice"
	}
	if why, ok := t.errSliceWhy[tn]; ok {
		return why
	}
	if t.errSliceWhy == nil {
		t.errSliceWhy = map[*types.TypeName]string{}
	}
	why := t.findErrSliceProblem(tn)
	t.errSliceWhy[tn] = why
	return why
}

func (t *translator) findErrSliceProblem(tn *types.TypeName) string {
	if tn.Exported() {
		return "the type " + tn.Name() + " is exported, so another package can write the slice"
	}
	if why := t.unsafeInProgram(); why != "" {
		return why
	}
	why := ""
	for _, file := range t.files {
		for _, d := range file.Decls {
			fd, _ := d.(*ast.FuncDecl)
			var stack []ast.Node
			hidden := 0
			ast.Inspect(d, func(n ast.Node) bool {
				if n == nil {
					if hides(stack[len(stack)-1]) {
						hidden--
					}
					stack = stack[:len(stack)-1]
					return true
				}
				if why != "" {
					return false
				}
				if e, ok := n.(ast.Expr); ok {
					checked := fd != nil && fd.Body != nil && t.provedFunc(fd) && hidden == 0
					if what := t.errSliceUse(tn, e, stack, fd, checked); what != "" {
						why = fmt.Sprintf("%s (%s)", what, t.shortPos(e.Pos()))
						return false
					}
				}
				stack = append(stack, n)
				if hides(n) {
					hidden++
				}
				return true
			})
		}
	}
	return why
}

// unsafeInProgram tells which code that can be in one program with the package
// can get at memory through a value that it cannot name, or gives "": a package
// that uses unsafe, reflect, cgo or assembly. It looks at the packages that
// import this one, directly or not, and at all that these import, also in other
// modules. A program of another module is not known here (docs/trust.md).
func (t *translator) unsafeInProgram() string {
	for _, f := range t.files {
		if t.fset.Position(f.Package).Filename == builtinsFile {
			continue
		}
		for _, imp := range f.Imports {
			if path, _ := strconv.Unquote(imp.Path.Value); givesUnsafe(path) {
				return "the package imports " + path + ", which can write the slice through the error"
			}
		}
		for _, d := range f.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && fd.Body == nil {
				return "the function " + fd.Name.Name + " has no body, so it can be assembly that writes the slice through the error"
			}
		}
	}
	// The library gives a reflect.Value to code that does not import reflect: json.UnsupportedValueError has one.
	for e, tv := range t.info.Types {
		if tv.Type != nil && ofReflect(tv.Type) {
			return "the package has a value of the type " + tv.Type.String() + " (" + t.shortPos(e.Pos()) + "), which can write the slice through the error"
		}
	}
	// A package of another module has no model, and the packages of importerLooks are not for one.
	if t.opts.Dir == "" || t.opts.source || t.opts.looks.off {
		return ""
	}
	root := moduleRoot(t.opts.Dir)
	if root == "" {
		return ""
	}
	g := t.importerGraphOf(root)
	if g.unsafe == nil {
		return "go2lean cannot read " + t.outsideFiles(root).unread
	}
	shared := t.sharedNodes(root)
	for _, at := range slices.Sorted(maps.Keys(g.unsafe)) {
		if !shared[at] {
			continue
		}
		if rel, err := filepath.Rel(realPath(root), at); err == nil && filepath.IsLocal(rel) {
			at = "./" + filepath.ToSlash(rel)
		}
		return "the package in " + at + ", which can be in one program with this one, uses unsafe, reflect, cgo or assembly, which can write the slice through the error"
	}
	return ""
}

// ofReflect tells if ty is a type of package reflect, or a pointer to one.
func ofReflect(ty types.Type) bool {
	if p, ok := types.Unalias(ty).(*types.Pointer); ok {
		ty = p.Elem()
	}
	n, ok := types.Unalias(ty).(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "reflect"
}

// errSliceUse tells which use of the slice type tn, in the expression e of the
// declaration fd, can write a slice that an error holds, or "". The path from
// the root to e is stack, and checked tells if a proof covers the code.
func (t *translator) errSliceUse(tn *types.TypeName, e ast.Expr, stack []ast.Node, fd *ast.FuncDecl, checked bool) string {
	up := func(i int) ast.Node {
		if i > len(stack) {
			return nil
		}
		return stack[len(stack)-i]
	}
	name := tn.Name()
	if id, ok := e.(*ast.Ident); ok {
		if inst, ok := t.info.Instances[id]; ok {
			for i := range inst.TypeArgs.Len() {
				if holdsType(inst.TypeArgs.At(i), tn, map[types.Type]bool{}) {
					return "a type argument has the type " + name
				}
			}
		}
		if t.info.Uses[id] == tn {
			return t.errSliceName(tn, id, stack, fd, checked)
		}
	}
	if _, ok := e.(*ast.ParenExpr); ok {
		return "" // the expression in it is checked, with this one as its parent
	}
	tv, ok := t.info.Types[e]
	if !ok || !tv.IsValue() && !tv.HasOk() {
		return ""
	}
	if what := errSliceCarried(tn, tv.Type, t); what != "" {
		if c, ok := up(1).(*ast.CallExpr); !ok || c.Fun != e {
			return what
		}
	}
	// The parent, and the expression that it has: e, or e in parentheses.
	var self ast.Node = e
	at := 1
	for {
		p, ok := up(at).(*ast.ParenExpr)
		if !ok {
			break
		}
		self, at = p, at+1
	}
	parent := up(at)
	switch {
	case t.errSliceNamed(tv.Type) == tn:
		return t.errSliceValue(tn, e, self, stack[:len(stack)-at+1], checked)
	case t.errSliceType(tv.Type) != tn:
		return ""
	}
	// A *T.
	switch p := parent.(type) {
	case *ast.StarExpr:
		return "" // *p is a T
	case *ast.SelectorExpr:
		if c, ok := up(at + 1).(*ast.CallExpr); ok && c.Fun == ast.Expr(p) {
			return "" // a method, whose body is checked
		}
		return "a method value keeps a *" + name
	case *ast.BinaryExpr:
		if t.info.Types[p.X].IsNil() || t.info.Types[p.Y].IsNil() {
			return ""
		}
		return "code compares a *" + name
	case *ast.KeyValueExpr:
		if p.Value == self {
			return t.errSliceKept(tn, t.typeOfField(p))
		}
	case *ast.CompositeLit:
		if st, ok := t.typeOf(p).Underlying().(*types.Struct); ok {
			for i, x := range p.Elts {
				if x == self {
					return t.errSliceKept(tn, st.Field(i).Type())
				}
			}
		}
	case *ast.ReturnStmt:
		// A function literal has no result of the type: it cannot name it.
		if fd != nil && !inFuncLit(stack) {
			if fn, ok := t.info.Defs[fd.Name].(*types.Func); ok {
				res := fn.Signature().Results()
				for i, x := range p.Results {
					if x == self && len(p.Results) == res.Len() {
						return t.errSliceKept(tn, res.At(i).Type())
					}
				}
			}
		}
	case *ast.AssignStmt:
		for i, x := range p.Lhs {
			if x == self {
				return "" // the right side is a *T too, or nil
			}
			if len(p.Lhs) == len(p.Rhs) && p.Rhs[i] == self {
				if id := identOf(x); id != nil && (id.Name == "_" || t.info.Defs[id] != nil) {
					return "" // a new variable has the type of its value
				}
				return t.errSliceKept(tn, t.typeOf(x))
			}
		}
	case *ast.ExprStmt:
		return "" // a call whose result nothing uses
	}
	return "code uses a *" + name + " other than to read it, to call a method of it or to give it on as a *" + name
}

// errSliceCarried tells how a value of the type ty can carry a *T that
// errSliceUse does not follow: a function value with a result *T, or the
// results of a call that has one among others. It gives "" for another type.
func errSliceCarried(tn *types.TypeName, ty types.Type, t *translator) string {
	has := func(tup *types.Tuple) bool {
		for i := range tup.Len() {
			if t.errSliceType(tup.At(i).Type()) == tn {
				return true
			}
		}
		return false
	}
	switch u := types.Unalias(ty).(type) {
	case *types.Tuple:
		if has(u) {
			return "a call gives a *" + tn.Name() + " and another value"
		}
	case *types.Signature:
		if has(u.Results()) || has(u.Params()) {
			return "code uses a function with a *" + tn.Name() + " in its type as a value"
		}
	}
	return ""
}

// errSliceKept is "" if a value of the type *T goes to a place of the same type.
func (t *translator) errSliceKept(tn *types.TypeName, to types.Type) string {
	if to != nil && t.errSliceType(to) == tn {
		return ""
	}
	return "code gives a *" + tn.Name() + " to a place of another type"
}

// typeOfField gives the type of the field that the element kv of a struct
// literal sets, or nil.
func (t *translator) typeOfField(kv *ast.KeyValueExpr) types.Type {
	if id, ok := kv.Key.(*ast.Ident); ok {
		if v, ok := t.info.Uses[id].(*types.Var); ok && v.IsField() {
			return v.Type()
		}
	}
	return nil
}

// inFuncLit tells if the path stack goes through a function literal.
func inFuncLit(stack []ast.Node) bool {
	for _, n := range stack {
		if _, ok := n.(*ast.FuncLit); ok {
			return true
		}
	}
	return false
}

// errSliceName is errSliceUse for the name of the type.
func (t *translator) errSliceName(tn *types.TypeName, id *ast.Ident, stack []ast.Node, fd *ast.FuncDecl, checked bool) string {
	n := len(stack)
	name := tn.Name()
	if n == 0 {
		return "" // not possible: a declaration is around it
	}
	switch p := stack[n-1].(type) {
	case *ast.StarExpr:
		if n < 4 {
			break
		}
		f, ok := stack[n-2].(*ast.Field)
		if !ok {
			break
		}
		for _, x := range f.Names {
			if s, ok := stack[n-4].(*ast.StructType); ok && s != nil && x.IsExported() {
				return "the exported field " + x.Name + " has the type *" + name
			}
		}
		list := stack[n-3].(*ast.FieldList)
		switch o := stack[n-4].(type) {
		case *ast.StructType:
			if len(f.Names) == 0 {
				return "a struct embeds *" + name // embed.go gives each one a name
			}
			return ""
		case *ast.FuncDecl:
			if o.Recv == list {
				return ""
			}
		case *ast.FuncType:
			if fd != nil && fd.Type == o && o.Results == list {
				if !fd.Name.IsExported() {
					return ""
				}
				return "the exported function " + fd.Name.Name + " gives a *" + name + " away"
			}
		}
	case *ast.ValueSpec:
		if p.Type != ast.Expr(id) || fd == nil {
			break
		}
		if !checked {
			return "code with no proof, or a function literal, a go or a defer statement, makes a value of the type " + name
		}
		for _, v := range p.Values {
			if !t.errSliceNew(v) {
				return "a variable of the type " + name + " starts with a slice that is not new"
			}
		}
		return ""
	case *ast.CallExpr:
		if len(p.Args) > 0 && p.Args[0] == ast.Expr(id) && checked {
			return "" // make: a function cannot have a type as an argument
		}
	case *ast.CompositeLit:
		if p.Type == ast.Expr(id) && checked {
			return ""
		}
	}
	return "code uses the type " + name + " other than as *" + name + " in an unexported field, a receiver or a result, or for a local variable"
}

// errSliceNew tells if e is new memory, or a part of a local array: the
// translator accepts that part only if nothing names the array after it.
func (t *translator) errSliceNew(e ast.Expr) bool {
	switch x := ast.Unparen(e).(type) {
	case *ast.CallExpr:
		id := identOf(x.Fun)
		if id == nil {
			return false
		}
		b, ok := t.info.Uses[id].(*types.Builtin)
		return ok && b.Name() == "make"
	case *ast.CompositeLit:
		return true
	case *ast.SliceExpr:
		id := identOf(x.X)
		if id == nil {
			return false
		}
		v, ok := t.info.Uses[id].(*types.Var)
		if !ok || isGlobalVar(v) {
			return false
		}
		_, ok = types.Unalias(v.Type()).Underlying().(*types.Array)
		return ok
	}
	return false
}

// errSliceValue is errSliceUse for an expression e of the type T. The
// expression in the parent, the last node of stack, is self: e, or e in
// parentheses.
func (t *translator) errSliceValue(tn *types.TypeName, e ast.Expr, self ast.Node, stack []ast.Node, checked bool) string {
	name := tn.Name()
	parent := stack[len(stack)-1]
	star, behind := e.(*ast.StarExpr)
	id, isVar := e.(*ast.Ident)
	if isVar {
		v, ok := t.info.Uses[id].(*types.Var)
		if !ok || v.IsField() || isGlobalVar(v) || !checked {
			return "code uses a variable of the type " + name + " that go2lean cannot follow"
		}
	}
	if !behind && !isVar {
		// make or a literal: the value of a new variable.
		switch p := parent.(type) {
		case *ast.ValueSpec:
			return ""
		case *ast.AssignStmt:
			if p.Tok == token.DEFINE && t.errSliceNew(e) {
				return ""
			}
		}
		return "code makes a value of the type " + name + " that is not the value of a new variable"
	}
	if behind {
		if t.errSliceType(t.typeOf(star.X)) != tn {
			return "code reads a value of the type " + name + " through another pointer"
		}
	}
	switch p := parent.(type) {
	case *ast.IndexExpr:
		if p.X != self {
			break
		}
		if !behind {
			if u, ok := stack[len(stack)-2].(*ast.UnaryExpr); ok && u.Op == token.AND {
				return "code takes the address of an element of a " + name
			}
			return ""
		}
		if t.errSliceElemRead(p, stack[:len(stack)-1]) {
			return ""
		}
		return "code can write an element of a " + name + " through a pointer"
	case *ast.CallExpr:
		if f := identOf(p.Fun); f != nil {
			if b, ok := t.info.Uses[f].(*types.Builtin); ok && (b.Name() == "len" || b.Name() == "cap") {
				return ""
			}
		}
	case *ast.RangeStmt:
		if p.X == self {
			return ""
		}
	case *ast.UnaryExpr:
		if p.Op != token.AND || behind {
			break
		}
		if r, ok := stack[len(stack)-2].(*ast.ReturnStmt); ok && len(r.Results) == 1 {
			return "" // the last use of the variable
		}
	}
	return "code uses a value of the type " + name + " other than to read an element or the length, to range over it or to return the address of a local variable"
}

// errSliceElemRead tells if the code around the element x, whose path from the
// root is stack, only reads it: a value of a basic type in an expression.
func (t *translator) errSliceElemRead(x ast.Expr, stack []ast.Node) bool {
	var self ast.Node = x
	for i := len(stack) - 1; i >= 0; i-- {
		switch p := stack[i].(type) {
		case *ast.ParenExpr:
			self = p
			continue
		case *ast.AssignStmt:
			for _, l := range p.Lhs {
				if l == self {
					return false
				}
			}
		case *ast.IncDecStmt:
			return false
		case *ast.UnaryExpr:
			return p.Op != token.AND
		case *ast.RangeStmt:
			return p.Key != self && p.Value != self
		}
		return true
	}
	return false
}
