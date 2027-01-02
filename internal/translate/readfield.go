package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strconv"
	"strings"
)

// A field that the program only reads through:
//
//	type bitReader struct {
//		in  []byte //lean:reads
//		off uint
//	}
//
//	func (b *bitReader) init(in []byte) { b.in = in }
//
// In Go, b.in and in are two names for one memory, and the model has two
// copies. They stay equal if nothing writes the memory while one of them can be
// read. The line has the two halves of that:
//
//   - No code writes the elements through the field. checkReadFields checks each
//     use of the field, in every function that go2lean reads, and keeps the
//     values that hold one where the flow of pairflow.go sees them. For a
//     //lean:trusted function that gives the field to assembly, the line is a
//     promise.
//   - No code writes them through another name while the field can be read. The
//     pairs of pairflow.go say where that is. So a store in the field is not an
//     error of the checks that follow no pairs, such as checkAliasing, and
//     a write through the struct, as of b.off, is not a write of the elements
//     (viaReads).

// isReadField tells if v is a field with //lean:reads of this package, or of a package
// that it imports if this one calls a function that sets such a field (depReadFields).
func (t *translator) isReadField(v *types.Var) bool {
	if t.readFields == nil {
		t.findReadFields()
	}
	return v != nil && t.readFields[v.Origin()]
}

// findReadFields finds the fields with a //lean:reads line.
func (t *translator) findReadFields() {
	t.readFields = map[*types.Var]bool{}
	for _, file := range t.files {
		ast.Inspect(file, func(n ast.Node) bool {
			st, ok := n.(*ast.StructType)
			if !ok {
				return true
			}
			for _, field := range st.Fields.List {
				for _, g := range []*ast.CommentGroup{field.Doc, field.Comment} {
					if !docHas(g, "//lean:reads") {
						continue
					}
					t.used[g] = true
					if why := t.readFieldError(g, field); why != "" {
						t.errorf(g.Pos(), "//lean:reads on a field %s", why)
						continue
					}
					for _, id := range field.Names {
						if v, ok := t.info.Defs[id].(*types.Var); ok {
							t.readFields[v.Origin()] = true
						}
					}
				}
			}
			return true
		})
	}
	deps, _ := t.depReadFields()
	for _, v := range deps {
		t.readFields[v] = true
	}
}

// depReadFields gives the //lean:reads fields of the packages that this one imports, if
// it uses a function of them that puts the memory of an argument in one. Each such
// field has its checks in its own package. Here the pairs follow the values that hold
// one, as in that package. hidden tells that they cannot follow each of these fields.
// It reports nothing and does not look at the fields of this package: checkReadKeepers
// runs before dropFailedUnreachable, which would drop an error of findReadFields.
func (t *translator) depReadFields() (out []*types.Var, hidden bool) {
	if !slices.ContainsFunc(t.files, func(file *ast.File) bool {
		found := false
		ast.Inspect(file, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok && !found {
				fn, ok := t.info.Uses[id].(*types.Func)
				found = ok && fn.Pkg() != nil && fn.Pkg() != t.pkg && t.keepsInRead(fn.Origin())
			}
			return !found
		})
		return found
	}) {
		return nil, false
	}
	if t.docsHave("//lean:system") || t.docsHave("//lean:heap") {
		return nil, true // as for a field of this package (readFieldError)
	}
	for _, p := range t.importsOf(t.pkg) {
		if !t.isDep(p) {
			continue
		}
		for _, at := range t.depModelOfPkg(p).readFields {
			tn, _ := p.Scope().Lookup(at.typ).(*types.TypeName)
			if tn == nil {
				hidden = true
				continue
			}
			if st, ok := tn.Type().Underlying().(*types.Struct); ok && at.field < st.NumFields() {
				out = append(out, st.Field(at.field).Origin())
			} else {
				hidden = true
			}
		}
	}
	return out, hidden
}

// readFieldAt is a //lean:reads field for the packages that import this one: a type of
// the package and the number of the field, or "" for a field of another struct.
type readFieldAt struct {
	typ   string
	field int
}

// ownReadFields gives the //lean:reads fields of this package.
func (t *translator) ownReadFields() (out []readFieldAt) {
	found := map[*types.Var]bool{}
	for _, name := range t.pkg.Scope().Names() {
		tn, ok := t.pkg.Scope().Lookup(name).(*types.TypeName)
		if !ok {
			continue
		}
		st, ok := tn.Type().Underlying().(*types.Struct)
		if !ok {
			continue
		}
		for i := range st.NumFields() {
			if v := st.Field(i).Origin(); v.Pkg() == t.pkg && t.isReadField(v) {
				found[v] = true
				out = append(out, readFieldAt{name, i})
			}
		}
	}
	for v := range t.readFields {
		if v.Pkg() == t.pkg && !found[v] {
			out = append(out, readFieldAt{})
		}
	}
	return out
}

func (t *translator) readFieldError(g *ast.CommentGroup, field *ast.Field) string {
	for _, c := range g.List {
		if kind, text, ok := cutDirective(c); ok && (kind != "reads" || strings.TrimSpace(text) != "") {
			return "has no arguments, and no other //lean: line with it"
		}
	}
	if t.docsHave("//lean:system") || t.docsHave("//lean:heap") {
		return "is not permitted in a package with //lean:system or //lean:heap"
	}
	st, ok := t.typeOf(field.Type).Underlying().(*types.Slice)
	if !ok || !noPointer(st.Elem()) {
		return "needs a slice of numbers or booleans"
	}
	if len(field.Names) == 0 || slices.ContainsFunc(field.Names, func(id *ast.Ident) bool { return id.IsExported() || id.Name == "_" }) {
		return "needs a name that is not exported: go2lean checks each use of the field, and another package could have one"
	}
	return ""
}

// docsHave tells if a declaration of the package has the line.
func (t *translator) docsHave(line string) bool {
	for _, file := range t.files {
		if slices.ContainsFunc(file.Comments, func(g *ast.CommentGroup) bool { return docHas(g, line) }) {
			return true
		}
	}
	return false
}

// hasReadField tells if a value of type ty can hold a struct with a
// //lean:reads field, as far as its type says.
func (t *translator) hasReadField(ty types.Type) bool {
	seen := map[types.Type]bool{}
	var has func(ty types.Type) bool
	has = func(ty types.Type) bool {
		if ty == nil || seen[ty] {
			return false
		}
		seen[ty] = true
		switch u := ty.Underlying().(type) {
		case *types.Struct:
			for v := range u.Fields() {
				if t.isReadField(v) || has(v.Type()) {
					return true
				}
			}
		case *types.Pointer:
			return has(u.Elem())
		case *types.Slice:
			return has(u.Elem())
		case *types.Array:
			return has(u.Elem())
		case *types.Chan:
			return has(u.Elem())
		case *types.Map:
			return has(u.Key()) || has(u.Elem())
		case *types.Tuple:
			for v := range u.Variables() {
				if has(v.Type()) {
					return true
				}
			}
		case *types.Signature:
			return has(u.Params()) || has(u.Results())
		}
		return false
	}
	return has(ty)
}

// readSelector tells if e is x.f for a //lean:reads field f.
func (t *translator) readSelector(e ast.Expr) bool {
	sel, ok := ast.Unparen(e).(*ast.SelectorExpr)
	if !ok {
		return false
	}
	s, ok := t.info.Selections[sel]
	if !ok || s.Kind() != types.FieldVal {
		return false
	}
	v, _ := s.Obj().(*types.Var)
	return t.isReadField(v)
}

// readStore tells if the assignment of r to l stores a slice in a //lean:reads
// field in a way that the pairs follow: r is a variable or a place, or a part
// of one.
func (t *translator) readStore(l, r ast.Expr) bool {
	return l != nil && t.readSelector(l) && t.readSource(r)
}

func (t *translator) readSource(r ast.Expr) bool {
	for {
		if _, ok := t.typeOf(r).Underlying().(*types.Slice); !ok || hasCall(t.info, r) {
			return false
		}
		switch x := ast.Unparen(r).(type) {
		case *ast.SliceExpr:
			r = x.X
			continue
		case *ast.Ident, *ast.SelectorExpr, *ast.IndexExpr, *ast.StarExpr:
			return true
		}
		return false
	}
}

// inReadStore tells if the slice expression se is the value, or a part of the
// value, that a readStore gives to the field.
func (f *funcCtx) inReadStore(se *ast.SliceExpr) bool {
	var e ast.Expr = se
	for {
		p, ok := f.parentOf(e).(*ast.SliceExpr)
		if !ok || ast.Unparen(p.X) != e {
			break
		}
		e = p
	}
	as, ok := f.parentOf(e).(*ast.AssignStmt)
	if !ok || len(as.Lhs) != len(as.Rhs) || f.litOf(as) != nil {
		return false
	}
	for i, r := range as.Rhs {
		if ast.Unparen(r) == e {
			return f.t.readStore(as.Lhs[i], r)
		}
	}
	return false
}

// viaReads tells if a write through the place p, which is r.a or a place around
// it or in it, cannot write the memory of the pair r, since a //lean:reads field
// is the only way from p to it.
func (fl *pairFlow) viaReads(r sharePair, p sharePlace) bool {
	t := fl.t
	path := r.a.path
	if p.v == r.a.v && len(p.path) > len(path) {
		if r.cell {
			return false
		}
		path = p.path
	}
	ty := t.substType(r.a.v.Type())
	own, slot := ty, false // the struct that has the place itself, or the type of the place
	for i, s := range path {
		if st, ok := ty.Underlying().(*types.Struct); ok {
			own = ty
			for v := range st.Fields() {
				if "."+v.Name() == s && t.isReadField(v) {
					if i < len(r.a.path) {
						// With cell and no step after it, the pair is two names for
						// the variable that has the slice.
						return i < len(path)-1 || !r.cell
					}
					slot = true // a write of the field itself: b.in = nil
				}
			}
			if slot {
				break
			}
		}
		ty = fl.typeAt(sharePlace{v: r.a.v, path: path[:i+1]})
		if ty == nil {
			return false
		}
	}
	if _, basic := ty.Underlying().(*types.Basic); !basic && !slot || len(path) == 0 || path[len(path)-1][0] != '.' {
		own = ty
	}
	other := fl.typeAt(r.b)
	if r.cell || other == nil || !t.hasReadField(own) || t.reaches(other, own, 8) {
		return false
	}
	// The flow lost the field, as after a call that writes the struct.
	if slot || len(path) == len(r.a.path) && t.allReadFields(ty) {
		return true
	}
	// The other place has only elements of slices of numbers.
	st, ok := other.Underlying().(*types.Slice)
	return ok && noPointer(st.Elem()) && t.onlyReadFields(ty, 8)
}

// readMoves gives the places in p where a call that writes p can put the memory at
// a, a place in p, if a is the memory of a //lean:reads field: checkReadFields lets
// each function put it only in such a field. It gives false if a is other memory, or
// if a value in p can have a number of such fields that its type does not say.
func (fl *pairFlow) readMoves(a, p sharePlace) ([]sharePlace, bool) {
	if len(a.path) <= len(p.path) || !fl.throughRead(a, len(p.path)) {
		return nil, false
	}
	ty := fl.typeAt(p)
	if ty == nil {
		return nil, false
	}
	var out []sharePlace
	var find func(ty types.Type, at sharePlace, in []types.Type) bool
	find = func(ty types.Type, at sharePlace, in []types.Type) bool {
		if slices.ContainsFunc(in, func(o types.Type) bool { return types.Identical(o, ty) }) || len(at.path) >= maxShareSteps {
			return false // a type that has itself in it
		}
		in = append(in[:len(in):len(in)], ty)
		if noPointer(ty) {
			return true
		}
		switch u := ty.Underlying().(type) {
		case *types.Pointer:
			return find(u.Elem(), at.at("*"), in)
		case *types.Slice:
			return noPointer(u.Elem())
		case *types.Struct:
			for v := range u.Fields() {
				f := at.at("." + v.Name())
				if fl.t.isReadField(v) {
					out = append(out, f)
				} else if !find(v.Type(), f, in) {
					return false
				}
			}
			return true
		}
		return false
	}
	if !find(ty, p, nil) {
		return nil, false
	}
	return out, true
}

// throughRead tells if the path of a, from the step n, has a //lean:reads field.
func (fl *pairFlow) throughRead(a sharePlace, n int) bool {
	for i := n; i < len(a.path); i++ {
		ty := fl.typeAt(sharePlace{v: a.v, path: a.path[:i]})
		if ty == nil {
			return false
		}
		st, ok := ty.Underlying().(*types.Struct)
		if !ok {
			continue
		}
		for v := range st.Fields() {
			if "."+v.Name() == a.path[i] && fl.t.isReadField(v) {
				return true
			}
		}
	}
	return false
}

// reaches tells if the memory that a value of type ty holds can have a place of the
// type own, be in one, or be in what a pointer of the type own points to.
func (t *translator) reaches(ty, own types.Type, depth int) bool {
	if depth == 0 {
		return true
	}
	if p, ok := own.Underlying().(*types.Pointer); ok {
		return t.reaches(ty, p.Elem(), depth-1)
	}
	var elem types.Type
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return u.Kind() == types.UnsafePointer
	case *types.Slice:
		elem = u.Elem()
	case *types.Pointer:
		elem = u.Elem()
	case *types.Array:
		return t.reaches(u.Elem(), own, depth-1)
	case *types.Struct:
		for v := range u.Fields() {
			if t.reaches(v.Type(), own, depth-1) {
				return true
			}
		}
		return false
	default:
		return true
	}
	return holdsPart(elem, own, false) || holdsPart(own, elem, true) || t.reaches(elem, own, depth-1)
}

// holdsPart tells if a value of type ty has a value of type part in it, with no pointer
// between them. With number, a field that is only a number does not count: no slice has
// it as an element without unsafe.
func holdsPart(ty, part types.Type, number bool) bool {
	if types.Identical(ty.Underlying(), part.Underlying()) {
		return true
	}
	switch u := ty.Underlying().(type) {
	case *types.Array:
		return holdsPart(u.Elem(), part, false)
	case *types.Struct:
		for v := range u.Fields() {
			if _, basic := v.Type().Underlying().(*types.Basic); !(basic && number) && holdsPart(v.Type(), part, number) {
				return true
			}
		}
	}
	return false
}

// onlyReadFields tells if a value of type ty has a //lean:reads field, or no
// slice, on each way to the elements of a slice or an array of numbers.
func (t *translator) onlyReadFields(ty types.Type, depth int) bool {
	if depth == 0 {
		return false
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return u.Kind() != types.UnsafePointer
	case *types.Pointer:
		return t.onlyReadStructs(u.Elem(), depth-1)
	case *types.Slice:
		return t.onlyReadStructs(u.Elem(), depth-1)
	case *types.Array:
		return t.onlyReadStructs(u.Elem(), depth-1)
	case *types.Struct:
		for v := range u.Fields() {
			if !t.isReadField(v) && !t.onlyReadFields(v.Type(), depth-1) {
				return false
			}
		}
		return true
	}
	return false
}

// allReadFields tells if the memory that a value of type ty holds is only that of
// its //lean:reads fields.
func (t *translator) allReadFields(ty types.Type) bool {
	switch u := ty.Underlying().(type) {
	case *types.Struct:
		for v := range u.Fields() {
			if !t.isReadField(v) && !t.allReadFields(v.Type()) {
				return false
			}
		}
		return true
	case *types.Array:
		return t.allReadFields(u.Elem())
	}
	return !mayHold(ty)
}

// onlyReadStructs is onlyReadFields for the type of the elements of a slice or an
// array, or of what a pointer points to: a number there can be an element of a
// slice of numbers.
func (t *translator) onlyReadStructs(ty types.Type, depth int) bool {
	switch ty.Underlying().(type) {
	case *types.Struct, *types.Array, *types.Pointer, *types.Slice:
		return t.onlyReadFields(ty, depth)
	}
	return false
}

// keepsInRead tells if the summary of fn has a pair that says that fn puts the
// memory of a parameter in a //lean:reads field of another one, as init does.
// Its callers see that only if they call it by name.
func (t *translator) keepsInRead(fn *types.Func) bool {
	if fn != nil && fn.Pkg() != t.pkg && t.isDep(fn.Pkg()) {
		return t.depModelOf(fn).readKeeps[funcKey(fn)]
	}
	if fn == nil || fn.Pkg() != t.pkg || len(t.readFields) == 0 && !t.anyReadField() {
		return false
	}
	sig, ok := fn.Type().(*types.Signature)
	if !ok || !slices.ContainsFunc(allParams(sig), func(p *types.Var) bool { return t.hasReadField(p.Type()) }) {
		return false
	}
	sum, ok := t.shareSumOf(fn)
	if !ok {
		return false
	}
	for _, r := range sum.sorted() {
		if !r.param && !isMove(r) && r.a.path[0][0] != '#' && r.b.path[0][0] != '#' {
			return true
		}
	}
	return false
}

// checkReadKeepers rejects each use of a function of another package that puts the
// memory of a parameter in a //lean:reads field, if the pairs cannot follow each such
// field (depReadFields): then nothing here would see a write of the memory while the
// field can be read. Code that go2lean does not translate can use such a function. Each
// contract of the package holds for the values that a call of it gets.
func (t *translator) checkReadKeepers() {
	if _, hidden := t.depReadFields(); !hidden {
		return
	}
	for _, file := range t.files {
		ast.Inspect(file, func(n ast.Node) bool {
			id, ok := n.(*ast.Ident)
			if !ok {
				return true
			}
			if fn, ok := t.info.Uses[id].(*types.Func); ok && fn.Pkg() != nil && fn.Pkg() != t.pkg && t.keepsInRead(fn.Origin()) {
				t.unsupportedShared(id, fn.Pkg().Name()+"."+funcKey(fn)+", which puts the memory of an argument in a //lean:reads field that go2lean cannot follow here: the package has //lean:system or //lean:heap, or the field is in a struct with no name", RuleSummary)
			}
			return true
		})
	}
}

// checkReadResult rejects an exported function that gives back a //lean:reads field
// with the memory of a parameter. In this package, confine keeps the result where
// the pairs follow it. In another package nothing does.
func (fl *pairFlow) checkReadResult(c *pairCheck) {
	if c.lit || !c.exported() || !fl.t.anyReadField() {
		return
	}
	at := c.f.fd.Name
	pos := fl.t.fset.Position(at.Pos())
	place := func(p sharePlace) (sharePlace, bool) {
		kind, num, _ := strings.Cut(p.path[0], "#")
		k, _ := strconv.Atoi(num)
		if kind == "" {
			return sharePlace{v: fl.results[k], path: p.path[1:]}, true
		}
		return sharePlace{v: fl.params[k], path: p.path[1:]}, false
	}
	for _, r := range fl.sum.sorted() {
		for _, r := range []sharePair{r, r.flip()} {
			a, result := place(r.a)
			b, other := place(r.b)
			if r.a, r.b = a, b; !result || other || c.seen[pos] || !fl.viaReads(r, a) || fl.viaReads(r.flip(), b) {
				continue
			}
			c.seen[pos] = true
			fl.t.unsupportedShared(at, "a result of an exported function with the memory of "+fl.name(b)+" in a //lean:reads field: its callers can be code that go2lean does not see", RuleSummary)
		}
	}
}

// checkReadStores rejects an assignment that gives a //lean:reads field the memory
// of a variable of the package, which a function that the body calls can write.
func (fl *pairFlow) checkReadStores(s shareState, dests map[int]pairDest, at ast.Node) {
	c := fl.check
	if c == nil || fl.quiet > 0 || s == nil || !fl.t.anyReadField() {
		return
	}
	pos := fl.t.fset.Position(at.Pos())
	for _, i := range slices.Sorted(maps.Keys(dests)) {
		d := dests[i].at
		for _, r := range s.sortedOf(d.v) {
			for _, r := range []sharePair{r, r.flip()} {
				if r.a.v != d.v || !comparablePaths(r.a.path, d.path) || c.seen[pos] || !fl.viaReads(r, r.a) {
					continue
				}
				if isGlobalVar(r.b.v) || isGlobalVar(d.v) {
					c.seen[pos] = true
					fl.t.unsupportedShared(at, "a //lean:reads field that shares its memory with another place, where one of the two is a variable of the package: go2lean does not see each write of it (use a local variable)", RuleHeap)
				}
			}
		}
	}
}

func (t *translator) anyReadField() bool {
	t.isReadField(nil)
	return len(t.readFields) > 0
}

// exported tells if code of another package can call the function. It cannot call a
// lifted literal (closurelift.go): only the function around it does, by name.
func (c *pairCheck) exported() bool {
	fd := c.f.fd
	return fd.Name.IsExported() && !(fd.Recv == nil && c.f.t.lifted[fd.Name.Name] != nil)
}

// readLeave tells why a parameter that the caller gets back cannot have the
// memory of another parameter in a //lean:reads field, or "".
func (c *pairCheck) readLeave() string {
	f := c.f
	switch {
	case c.lit || f.fd == nil:
		return "a function literal"
	case f.fd.Recv != nil && f.t.interfaceMethod(f.fd.Name.Name):
		return "a method that an interface can call"
	}
	return ""
}

// checkReadFields rejects each use of a //lean:reads field in the body of the
// function that can write its elements, or give them a name that the checks do
// not follow, and each use of a value that holds such a field where the pairs of
// pairflow.go do not follow it.
func (f *funcCtx) checkReadFields() {
	t := f.t
	if !t.anyReadField() {
		return
	}
	trusted := docHas(f.fd.Doc, "//lean:trusted")
	r := &readUses{f: f, trusted: trusted, names: map[*types.Var]bool{}}
	r.confine()
	// The names of the elements: v := b.in[i:].
	for n := -1; n != len(r.names); {
		n = len(r.names)
		ast.Inspect(f.fd.Body, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.AssignStmt:
				if len(n.Lhs) == len(n.Rhs) {
					for i, e := range n.Rhs {
						r.name(n.Lhs[i], e)
					}
				}
			case *ast.ValueSpec:
				if len(n.Names) == len(n.Values) {
					for i, e := range n.Values {
						r.name(n.Names[i], e)
					}
				}
			}
			return true
		})
	}
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		if e, ok := n.(ast.Expr); ok && r.reads(e) {
			if why := r.use(e); why != "" {
				t.unsupportedShared(e, "the elements of a //lean:reads field "+why, RuleHeap)
			}
		}
		return true
	})
}

type readUses struct {
	f       *funcCtx
	trusted bool
	names   map[*types.Var]bool // the local variables with the elements of a field
}

// reads tells if e is a //lean:reads field, or a name of its elements.
func (r *readUses) reads(e ast.Expr) bool {
	t := r.f.t
	if id, ok := e.(*ast.Ident); ok {
		v, _ := t.info.Uses[id].(*types.Var)
		return v != nil && r.names[v]
	}
	_, ok := e.(*ast.SelectorExpr)
	return ok && t.readSelector(e)
}

// name records l as a name of the elements of a field if e has them.
func (r *readUses) name(l, e ast.Expr) {
	for {
		se, ok := ast.Unparen(e).(*ast.SliceExpr)
		if !ok {
			break
		}
		e = se.X
	}
	if !r.reads(ast.Unparen(e)) {
		return
	}
	if id, ok := ast.Unparen(l).(*ast.Ident); ok {
		if v, ok := r.f.t.info.ObjectOf(id).(*types.Var); ok {
			r.names[v] = true
		}
	}
}

// use gives why the use of e, the elements of a field, is not permitted, or "".
func (r *readUses) use(e ast.Expr) string {
	f, t := r.f, r.f.t
	if id, ok := e.(*ast.Ident); ok {
		v := t.info.Uses[id].(*types.Var)
		if !f.isLocalVar(v) || isGlobalVar(v) {
			return "in a variable that is not a new one of the function (use a new name, v := x.f)"
		}
		if f.litOf(id) != f.litOf(posNode(v.Pos())) {
			return "in a function literal"
		}
	}
	const store = "in a place where go2lean does not see each read of them (use them there, or copy them)"
	whole := true // e is the field or the name, and not a part
	for {
		p := f.parentOf(e)
		is := func(x ast.Expr) bool { return x != nil && ast.Unparen(x) == e }
		switch p := p.(type) {
		case *ast.SliceExpr:
			if !is(p.X) {
				return ""
			}
			e, whole = p, false
			continue
		case *ast.IndexExpr:
			if !is(p.X) {
				return ""
			}
			return r.element(p)
		case *ast.AssignStmt:
			for i, l := range p.Lhs {
				if !is(l) {
					continue
				}
				if !whole {
					return store
				}
				if _, name := e.(*ast.Ident); !name && f.litOf(e) != nil && !(len(p.Lhs) == len(p.Rhs) && isNil(t.info, p.Rhs[i])) {
					return "with a new slice in a function literal: go2lean does not follow it (set the field in the function)"
				}
				return ""
			}
			for i, x := range p.Rhs {
				if is(x) && len(p.Lhs) == len(p.Rhs) {
					return r.target(p.Lhs[i], store)
				}
			}
			return store
		case *ast.ValueSpec:
			return "" // a name: checked at its uses
		case *ast.KeyValueExpr:
			if id, ok := p.Key.(*ast.Ident); ok && is(p.Value) {
				if v, _ := t.info.Uses[id].(*types.Var); v != nil && v.IsField() && t.isReadField(v) {
					return ""
				}
			}
			return store
		case *ast.BinaryExpr:
			return "" // a slice is compared with nil only
		case *ast.RangeStmt:
			if is(p.X) {
				return ""
			}
			return store
		case *ast.CallExpr:
			return r.arg(p, e, store)
		}
		return store
	}
}

// target gives why the elements of a field cannot go in l.
func (r *readUses) target(l ast.Expr, store string) string {
	if isBlank(l) || r.f.t.readSelector(l) {
		return ""
	}
	if _, ok := ast.Unparen(l).(*ast.Ident); ok {
		return "" // a name: use checks its uses
	}
	return store
}

// element gives why the use of the element ix is not a read of it, or "".
func (r *readUses) element(ix ast.Expr) string {
	const write = "can be written here: the line says that nothing writes them through the field"
	is := func(x ast.Expr) bool { return x != nil && ast.Unparen(x) == ix }
	switch p := r.f.parentOf(ix).(type) {
	case *ast.AssignStmt:
		if slices.ContainsFunc(p.Lhs, is) {
			return write
		}
	case *ast.IncDecStmt:
		return write
	case *ast.RangeStmt:
		if is(p.Key) || is(p.Value) {
			return write
		}
	case *ast.UnaryExpr:
		if p.Op == token.AND {
			return r.address(p, write)
		}
	case *ast.SelectorExpr:
		return write // a method of the type of the element
	case *ast.SliceExpr:
		if is(p.X) {
			return write // an array at the address of an element, and not a bound
		}
	case *ast.IndexExpr:
		if is(p.X) {
			return r.element(p)
		}
	}
	return ""
}

// address gives write if the use of e, the address of an element, is not a
// comparison with the address of another one, or a use in a trusted function that
// reads the element or gives the address to assembly.
func (r *readUses) address(e ast.Expr, write string) string {
	t := r.f.t
	if p, ok := r.f.parentOf(e).(*ast.BinaryExpr); ok {
		if a, _ := t.firstElems(p); a != nil {
			return "" // &x.f[0] == &b[0] keeps no address
		}
	}
	for r.trusted {
		switch p := r.f.parentOf(e).(type) {
		case *ast.StarExpr:
			return r.element(p)
		case *ast.CallExpr:
			if t.info.Types[p.Fun].IsType() || t.isUnsafeCall(p, "Add") {
				e = p // (*T)(e), unsafe.Pointer(e), unsafe.Add(e, i)
				continue
			}
			if r.isAsm(p) {
				return "" // the promise of the trusted function
			}
		}
		break
	}
	return write
}

// arg gives why the call c can write or keep e, the elements of a field, or "".
func (r *readUses) arg(c *ast.CallExpr, e ast.Expr, store string) string {
	t := r.f.t
	i := slices.IndexFunc(c.Args, func(a ast.Expr) bool { return ast.Unparen(a) == e })
	if i < 0 {
		return store
	}
	if tv := t.info.Types[c.Fun]; tv.IsType() {
		if isString(tv.Type) {
			return ""
		}
		return store
	}
	if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok {
		if b, ok := t.info.Uses[id].(*types.Builtin); ok {
			switch b.Name() {
			case "len", "cap", "print", "println":
				return ""
			case "copy":
				if i == 1 {
					return ""
				}
			case "append":
				if i > 0 && c.Ellipsis.IsValid() {
					return ""
				}
			}
			return "can be written here: the line says that nothing writes them through the field"
		}
	}
	if t.isUnsafeCall(c, "SliceData") {
		return r.address(c, "can be written here: the line says that nothing writes them through the field")
	}
	if r.trusted && r.isAsm(c) {
		return "" // the promise of the trusted function
	}
	const call = "in a call of a function that can write or keep them, or give them back"
	fn := t.callee(c)
	if fn == nil || fn.Pkg() == nil {
		return call
	}
	fn = fn.Origin()
	sig := fn.Type().(*types.Signature)
	if !t.isProgramFunc(fn) {
		// slices.Clone gives back only numbers (elems).
		std, ok := stdReadsOf(fn)
		reads := ok && !std.alias && std.from == 0 && std.to == 0 && std.calls == nil && fn.Name() != "Errorf"
		if reads && !slices.ContainsFunc(t.inoutArgs(c), func(a ast.Expr) bool { return ast.Unparen(a) == e }) {
			return ""
		}
		return call
	}
	if sig.Recv() != nil && types.IsInterface(sig.Recv().Type()) || sig.Variadic() && i >= sig.Params().Len()-1 {
		return call
	}
	k := i
	if sig.Recv() != nil {
		k++
	}
	if slices.Contains(t.inoutOf(fn), k) || t.keeps(fn, k) || t.keepsInRead(fn) {
		return call
	}
	if fn.Pkg() == t.pkg && t.paramUses[fn] != nil && t.paramUse(fn, k)&^usedHook != 0 {
		return call // a trusted function
	}
	for res := range sig.Results().Len() {
		if _, set := t.sharedArgs(c, res); (set[k] || set[-1]) && mayHold(sig.Results().At(res).Type()) {
			return call
		}
	}
	return ""
}

// isAsm tells if c calls a function of the package with no body.
func (r *readUses) isAsm(c *ast.CallExpr) bool {
	fn := r.f.t.callee(c)
	if fn == nil || fn.Pkg() != r.f.t.pkg {
		return false
	}
	fd := r.f.t.declOf(fn)
	return fd != nil && fd.Body == nil
}

// confine rejects the uses of a value that holds a //lean:reads field where the
// pairs do not follow it: a function literal, defer, go, a channel, an interface,
// a type parameter, a panic, and a function of the library.
func (r *readUses) confine() {
	f, t := r.f, r.f.t
	seen := map[token.Pos]bool{}
	reject := func(n ast.Node, where string) {
		if !seen[n.Pos()] {
			seen[n.Pos()] = true
			t.unsupportedShared(n, "a value with a //lean:reads field "+where+": go2lean does not follow the memory of the field there", RuleHeap)
		}
	}
	holds := func(e ast.Expr) bool {
		tv, ok := t.info.Types[e]
		return ok && !tv.IsType() && tv.Type != nil && t.hasReadField(tv.Type)
	}
	// within rejects each value in n that holds a field; from says that only the
	// variables that n does not declare count.
	within := func(n ast.Node, where string, outside bool) {
		ast.Inspect(n, func(m ast.Node) bool {
			if sel, ok := m.(*ast.SelectorExpr); ok && !holds(sel) && !t.readSelector(sel) && t.isFieldPath(sel) {
				return false // w.state is no such field and holds none: nothing here has the memory
			}
			if id, ok := m.(*ast.Ident); ok {
				if v, ok := t.info.Uses[id].(*types.Var); ok && !v.IsField() && t.hasReadField(v.Type()) && !(outside && in(n, posNode(v.Pos()))) {
					reject(id, where)
				}
			} else if e, ok := m.(ast.Expr); ok && !outside && holds(e) {
				reject(e, where)
			}
			return true
		})
	}
	into := func(ty types.Type, e ast.Expr) {
		if ty == nil || e == nil || !holds(e) {
			return
		}
		if types.IsInterface(ty) {
			reject(e, "in an interface")
		}
	}
	sigOf := func(n ast.Node) *types.Signature {
		if lit := f.litOf(n); lit != nil {
			sig, _ := t.typeOf(lit).(*types.Signature)
			return sig
		}
		return f.sig
	}
	called := map[*ast.Ident]bool{}
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			within(n, "in a function literal", true)
		case *ast.GoStmt:
			within(n, "in a go statement", false)
		case *ast.DeferStmt:
			within(n, "in a deferred call", false)
		case *ast.SendStmt:
			within(n, "in a channel", false)
		case *ast.UnaryExpr:
			if n.Op == token.ARROW {
				within(n, "in a channel", false)
			}
		case *ast.AssignStmt:
			if len(n.Lhs) == len(n.Rhs) {
				for i, l := range n.Lhs {
					if !isBlank(l) {
						into(t.typeOf(l), n.Rhs[i])
					}
				}
			} else if tup, ok := t.typeOf(n.Rhs[0]).(*types.Tuple); ok {
				for i, l := range n.Lhs {
					lt := t.typeOf(l)
					if !isBlank(l) && lt != nil && types.IsInterface(lt) && t.hasReadField(tup.At(i).Type()) {
						reject(l, "in an interface")
					}
				}
			}
		case *ast.ValueSpec:
			if n.Type != nil {
				for _, e := range n.Values {
					into(t.typeOf(n.Type), e)
				}
			}
		case *ast.ReturnStmt:
			if sig := sigOf(n); sig != nil && sig.Results().Len() == len(n.Results) {
				for i, e := range n.Results {
					into(sig.Results().At(i).Type(), e)
				}
			}
		case *ast.CompositeLit:
			ty := t.typeOf(n).Underlying()
			if p, ok := ty.(*types.Pointer); ok {
				ty = p.Elem().Underlying()
			}
			for i, el := range n.Elts {
				kv, _ := el.(*ast.KeyValueExpr)
				if kv != nil {
					el = kv.Value
				}
				switch u := ty.(type) {
				case *types.Struct:
					if kv != nil {
						into(t.info.Uses[kv.Key.(*ast.Ident)].Type(), el)
					} else {
						into(u.Field(i).Type(), el)
					}
				case *types.Slice:
					into(u.Elem(), el)
				case *types.Array:
					into(u.Elem(), el)
				case *types.Map:
					into(u.Elem(), el)
					into(u.Key(), kv.Key)
				}
			}
		case *ast.CallExpr:
			if fn := t.callee(n); fn != nil && in(f.fd.Body, n) {
				called[identOf(calledExpr(n))] = true
			}
			r.call(n, holds, into, reject)
		}
		return true
	})
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		if inst, ok := t.info.Instances[id]; ok {
			for ty := range inst.TypeArgs.Types() {
				if t.hasReadField(ty) {
					reject(id, "as a type argument")
				}
			}
		}
		if fn, ok := t.info.Uses[id].(*types.Func); ok && t.keepsInRead(fn.Origin()) {
			if !called[id] || f.litOf(id) != nil {
				reject(id, "in a function that is not called at once by name")
			}
		}
		return true
	})
}

// isFieldPath tells if e is a field of a variable, such as w.state or w.p.n.
func (t *translator) isFieldPath(e ast.Expr) bool {
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			return true
		case *ast.StarExpr:
			e = x.X
		case *ast.SelectorExpr:
			if s, ok := t.info.Selections[x]; !ok || s.Kind() != types.FieldVal {
				return false
			}
			e = x.X
		default:
			return false
		}
	}
}

// calledExpr gives the function of the call c, with no type arguments.
func calledExpr(c *ast.CallExpr) ast.Expr {
	fun := ast.Unparen(c.Fun)
	switch x := fun.(type) {
	case *ast.IndexExpr:
		fun = ast.Unparen(x.X)
	case *ast.IndexListExpr:
		fun = ast.Unparen(x.X)
	}
	if sel, ok := fun.(*ast.SelectorExpr); ok {
		return sel.Sel
	}
	return fun
}

// call rejects a call that takes a value with a //lean:reads field where the
// pairs do not follow it.
func (r *readUses) call(c *ast.CallExpr, holds func(ast.Expr) bool, into func(types.Type, ast.Expr), reject func(ast.Node, string)) {
	t := r.f.t
	if tv := t.info.Types[c.Fun]; tv.IsType() {
		if len(c.Args) != 1 || !holds(c.Args[0]) {
			return
		}
		into(tv.Type, c.Args[0])
		if !sameFields(t.typeOf(c.Args[0]), tv.Type) {
			reject(c, "converted to another type")
		}
		return
	}
	if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok {
		if b, ok := t.info.Uses[id].(*types.Builtin); ok {
			if b.Name() == "panic" && holds(c.Args[0]) {
				reject(c.Args[0], "in a panic")
			}
			return
		}
	}
	fn := t.callee(c)
	sig, _ := t.typeOf(c.Fun).(*types.Signature)
	if sig == nil {
		return
	}
	library := fn != nil && !t.isProgramFunc(fn.Origin()) && !t.readsAll(fn.Origin())
	for i, a := range c.Args {
		if library && holds(a) {
			reject(a, "in a call of the library")
		}
		n := sig.Params().Len()
		switch {
		case sig.Variadic() && i >= n-1 && !c.Ellipsis.IsValid():
			into(sig.Params().At(n-1).Type().(*types.Slice).Elem(), a)
		case i < n:
			into(sig.Params().At(i).Type(), a)
		}
	}
}

// sameFields tells if a conversion from a to b keeps the fields: the structs
// that the two types have at the same place are one declaration.
func sameFields(a, b types.Type) bool {
	for {
		pa, ok := a.Underlying().(*types.Pointer)
		pb, ok2 := b.Underlying().(*types.Pointer)
		if !ok || !ok2 {
			break
		}
		a, b = pa.Elem(), pb.Elem()
	}
	if types.Identical(a, b) {
		return true
	}
	sa, ok := a.Underlying().(*types.Struct)
	sb, ok2 := b.Underlying().(*types.Struct)
	if !ok || !ok2 || sa.NumFields() != sb.NumFields() {
		return false
	}
	for i := range sa.NumFields() {
		if sa.Field(i).Origin() != sb.Field(i).Origin() {
			return false
		}
	}
	return true
}
