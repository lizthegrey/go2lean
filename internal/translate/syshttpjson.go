package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"reflect"
	"slices"
)

// b, err := json.Marshal(n) in a handler (#928), for a node n (syshttpreads.go)
// or a captured struct. The model knows no bytes and no error: only what Marshal
// reads, and under which lock.
//
// Marshal must run no code of the program but a MarshalJSON of this form, for a
// lock of the node:
//
//	func (n *T) MarshalJSON() ([]byte, error) {
//		type alias T
//		n.mu.RLock()
//		defer n.mu.RUnlock()
//		return json.Marshal((*alias)(n))
//	}
//
// This does not depend on the version of encoding/json, which knows different
// methods and options: a type with a method of any version is an error, and the
// model reads each field that one of them can read. With no code of the program
// a panic is not possible, so the lock is free again.

// jsonHooks are the methods that a version of encoding/json calls. IsZero is
// for the option omitzero.
var jsonHooks = []string{"MarshalJSON", "MarshalJSONTo", "MarshalText", "AppendText", "IsZero"}

// httpJSON has the calls of json.Marshal in the handlers, and in the methods that
// they run. The model of the sequential code does not have to know them.
type httpJSON struct {
	calls   map[*ast.CallExpr]bool
	methods map[*ast.CallExpr][]*ast.FuncDecl
}

// httpJSONCalls finds them. A call that is not here gives the error of
// json.go.
func (t *translator) httpJSONCalls() *httpJSON {
	if t.httpJSON != nil {
		return t.httpJSON
	}
	t.httpJSON = &httpJSON{calls: map[*ast.CallExpr]bool{}, methods: map[*ast.CallExpr][]*ast.FuncDecl{}}
	for _, lit := range t.httpHandlerLits() {
		ast.Inspect(lit.Body, func(n ast.Node) bool {
			c, ok := n.(*ast.CallExpr)
			if !ok || !t.jsonMarshal(c) {
				return true
			}
			ms, why := t.jsonReads(t.info.TypeOf(c.Args[0]))
			if why != "" {
				return true
			}
			t.httpJSON.calls[c] = true
			t.httpJSON.methods[c] = ms
			for _, m := range ms {
				ast.Inspect(m.Body, func(n ast.Node) bool {
					if c, ok := n.(*ast.CallExpr); ok && t.jsonMarshal(c) {
						t.httpJSON.calls[c] = true
					}
					return true
				})
			}
			return true
		})
	}
	return t.httpJSON
}

func (t *translator) jsonMarshal(c *ast.CallExpr) bool {
	return len(c.Args) == 1 && isPkgFunc(t.info, c, "encoding/json", "Marshal")
}

// jsonReads gives the MarshalJSON methods that json.Marshal runs for a struct or
// a pointer to one, or why the model cannot follow it.
func (t *translator) jsonReads(ty types.Type) (methods []*ast.FuncDecl, why string) {
	seen := map[types.Type]bool{}
	locked := false // in the fields of a node that has its lock
	var value func(ty types.Type, direct bool) string
	node := func(ty types.Type) string {
		if !sysPtr(ty) {
			return "a pointer to a type with no model"
		}
		el := types.Unalias(types.Unalias(ty).(*types.Pointer).Elem())
		if seen[el] {
			return "a type with a map of pointers to itself"
		}
		seen[el] = true
		defer delete(seen, el)
		if len(jsonHooksOf(el)) == 0 {
			return value(el, true)
		}
		m, _ := t.jsonMethod(el)
		if m == nil {
			return "a method " + jsonHooksOf(el)[0] + " that is not in the form of the documentation"
		}
		if locked {
			// A request would wait for this lock while it has the other one. Two
			// requests can then be a part of one deadlock, and the model has one
			// (syshttpreads.go, issue #1772).
			return "a method MarshalJSON that takes a lock inside the lock of another node"
		}
		locked = true
		defer func() { locked = false }()
		if !slices.Contains(methods, m) {
			methods = append(methods, m)
		}
		return t.jsonFields(sysStruct(el), value)
	}
	value = func(ty types.Type, direct bool) string {
		ty = types.Unalias(ty)
		if hooks := jsonHooksOf(ty); len(hooks) != 0 {
			m, why := t.jsonFieldMethod(ty, hooks)
			if m != nil && !slices.Contains(methods, m) {
				methods = append(methods, m)
			}
			return why
		}
		switch u := ty.Underlying().(type) {
		case *types.Basic:
			if u.Info()&(types.IsString|types.IsInteger|types.IsBoolean) != 0 {
				return ""
			}
		case *types.Pointer:
			// The model has no value for such a field of a struct, and each
			// statement that gives it one is an error (fieldKind). So it is
			// nil, and JSON gives null with no call.
			if direct && !sysIntBool(u.Elem()) {
				return ""
			}
		case *types.Slice:
			return value(u.Elem(), false)
		case *types.Array:
			return value(u.Elem(), false)
		case *types.Map:
			if why := value(u.Key(), false); why != "" {
				return why
			}
			if sysMapPtr(ty) && direct {
				return node(u.Elem())
			}
			return value(u.Elem(), false)
		case *types.Struct:
			if sysStruct(ty) == nil {
				break
			}
			if !direct {
				value := value
				return t.jsonFields(u, func(ty types.Type, _ bool) string { return value(ty, false) })
			}
			return t.jsonFields(u, value)
		}
		return "the type " + types.TypeString(ty, types.RelativeTo(t.pkg))
	}
	if ty == nil || sysStruct(ty) == nil {
		return nil, "a value that is no struct"
	}
	if _, ptr := types.Unalias(ty).(*types.Pointer); ptr {
		why = node(ty)
	} else {
		why = value(ty, true)
	}
	return methods, why
}

// jsonFields refuses an embedded field: JSON has its fields also if its own name
// is not exported. go2lean gives some of them a name (embed.go).
func (t *translator) jsonFields(st *types.Struct, value func(ty types.Type, direct bool) string) string {
	for i := 0; i < st.NumFields(); i++ {
		if t.isEmbedded(st.Field(i)) {
			return "the embedded field " + st.Field(i).Name()
		}
		if jsonField(st, i) {
			if why := value(st.Field(i).Type(), true); why != "" {
				return why + " in the field " + st.Field(i).Name()
			}
		}
	}
	return ""
}

// jsonFieldMethod says why the methods hooks of the type ty of a field are an
// error, or "". It gives the method if it is one of this package.
func (t *translator) jsonFieldMethod(ty types.Type, hooks []string) (*ast.FuncDecl, string) {
	why := "a method " + hooks[0]
	sel := types.NewMethodSet(ty).Lookup(nil, "MarshalJSON")
	if len(hooks) != 1 || sel == nil || len(sel.Index()) != 1 || !sysVal(ty) || jsonHasNodes(ty) {
		return nil, why
	}
	fn := sel.Obj().(*types.Func)
	if !jsonMarshaler(fn) {
		return nil, why + " with another signature than json.Marshaler"
	}
	if pure := t.jsonPure(fn); pure != "" {
		return nil, why + " with " + pure
	}
	var fd *ast.FuncDecl
	t.eachFunc(func(d *ast.FuncDecl, f *types.Func) {
		if f == fn {
			fd = d
		}
	})
	return fd, ""
}

// jsonHasNodes says that a value of the type has a map of pointers in it.
func jsonHasNodes(ty types.Type) bool {
	switch u := ty.Underlying().(type) {
	case *types.Map:
		return sysMapPtr(ty) || jsonHasNodes(u.Elem())
	case *types.Slice:
		return jsonHasNodes(u.Elem())
	case *types.Array:
		return jsonHasNodes(u.Elem())
	case *types.Struct:
		for i := range u.NumFields() {
			if jsonHasNodes(u.Field(i).Type()) {
				return true
			}
		}
	}
	return false
}

// jsonField says that a version of encoding/json can read the field i.
func jsonField(st *types.Struct, i int) bool {
	return st.Field(i).Exported() && reflect.StructTag(st.Tag(i)).Get("json") != "-"
}

// jsonHooksOf gives the methods of jsonHooks that ty or a pointer to it has.
func jsonHooksOf(ty types.Type) []string {
	var out []string
	ms := types.NewMethodSet(types.NewPointer(ty))
	if types.IsInterface(ty) {
		ms = types.NewMethodSet(ty)
	}
	for i := 0; i < ms.Len(); i++ {
		if name := ms.At(i).Obj().Name(); slices.Contains(jsonHooks, name) {
			out = append(out, name)
		}
	}
	return out
}

// jsonMarshaler says that the method MarshalJSON has the signature of
// json.Marshaler. encoding/json ignores another one, and reads the fields.
func jsonMarshaler(fn *types.Func) bool {
	sig := fn.Type().(*types.Signature)
	return !sig.Variadic() && sig.Params().Len() == 0 && sig.Results().Len() == 2 &&
		types.Identical(sig.Results().At(0).Type(), types.NewSlice(types.Typ[types.Byte])) &&
		types.Identical(sig.Results().At(1).Type(), types.Universe.Lookup("error").Type())
}

// jsonMethod gives the MarshalJSON of the struct type el, in the form above, and
// the field of its lock.
func (t *translator) jsonMethod(el types.Type) (*ast.FuncDecl, int) {
	named, ok := el.(*types.Named)
	if hooks := jsonHooksOf(el); !ok || named.TypeArgs().Len() != 0 || len(hooks) != 1 || hooks[0] != "MarshalJSON" {
		return nil, 0
	}
	var fd *ast.FuncDecl
	for _, f := range t.files {
		for _, d := range f.Decls {
			if m, ok := d.(*ast.FuncDecl); ok && m.Recv != nil && m.Name.Name == "MarshalJSON" && m.Body != nil {
				if p, ok := types.Unalias(t.info.TypeOf(m.Recv.List[0].Type)).(*types.Pointer); ok && types.Identical(p.Elem(), el) {
					fd = m
				}
			}
		}
	}
	if fd == nil || hasDirective(fd.Doc) || len(fd.Recv.List[0].Names) != 1 || len(fd.Body.List) != 4 {
		return nil, 0
	}
	if fn, _ := t.info.Defs[fd.Name].(*types.Func); fn == nil || !jsonMarshaler(fn) {
		return nil, 0
	}
	recv := t.info.Defs[fd.Recv.List[0].Names[0]]
	decl, ok1 := fd.Body.List[0].(*ast.DeclStmt)
	lock, ok2 := fd.Body.List[1].(*ast.ExprStmt)
	unlock, ok3 := fd.Body.List[2].(*ast.DeferStmt)
	ret, ok4 := fd.Body.List[3].(*ast.ReturnStmt)
	if recv == nil || !ok1 || !ok2 || !ok3 || !ok4 || len(ret.Results) != 1 {
		return nil, 0
	}
	// type alias T: a type with the fields of T and no methods.
	gd, ok := decl.Decl.(*ast.GenDecl)
	if !ok || gd.Tok != token.TYPE || len(gd.Specs) != 1 {
		return nil, 0
	}
	ts := gd.Specs[0].(*ast.TypeSpec)
	alias, _ := t.info.Defs[ts.Name].(*types.TypeName)
	if alias == nil || ts.Assign.IsValid() || ts.TypeParams != nil || !types.Identical(t.info.TypeOf(ts.Type), el) {
		return nil, 0
	}
	call, _ := ast.Unparen(lock.X).(*ast.CallExpr)
	i, name := t.jsonLock(call, recv, named)
	j, un := t.jsonLock(unlock.Call, recv, named)
	if i < 0 || i != j || un != map[string]string{"Lock": "Unlock", "RLock": "RUnlock"}[name] {
		return nil, 0
	}
	c, ok := ast.Unparen(ret.Results[0]).(*ast.CallExpr)
	if !ok || !t.jsonMarshal(c) {
		return nil, 0
	}
	conv, ok := ast.Unparen(c.Args[0]).(*ast.CallExpr)
	if !ok || len(conv.Args) != 1 || !t.info.Types[conv.Fun].IsType() || !types.Identical(t.info.TypeOf(conv), types.NewPointer(alias.Type())) {
		return nil, 0
	}
	if id, ok := ast.Unparen(conv.Args[0]).(*ast.Ident); !ok || t.info.Uses[id] != recv {
		return nil, 0
	}
	return fd, i
}

// jsonLock matches n.mu.M() for a lock mu that is a field of the type of n. It
// gives the field, or -1, and M.
func (t *translator) jsonLock(c *ast.CallExpr, n types.Object, ty *types.Named) (int, string) {
	if c == nil {
		return -1, ""
	}
	m, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return -1, ""
	}
	mu, ok := ast.Unparen(m.X).(*ast.SelectorExpr)
	if !ok {
		return -1, ""
	}
	id, ok := ast.Unparen(mu.X).(*ast.Ident)
	if !ok || t.info.Uses[id] != n {
		return -1, ""
	}
	st := ty.Underlying().(*types.Struct)
	for i := 0; i < st.NumFields(); i++ {
		if path, name, ptr := sysNamed(st.Field(i).Type()); st.Field(i) == t.info.Uses[mu.Sel] &&
			path == "sync" && !ptr && (name == "Mutex" || name == "RWMutex") {
			return i, m.Sel.Name
		}
	}
	return -1, ""
}

// marshal matches b, err := json.Marshal(e) for a node or a captured struct e,
// and gives e.
func (h *httpHandlerReads) marshal(st ast.Stmt) ast.Expr {
	a, ok := st.(*ast.AssignStmt)
	if !ok || a.Tok != token.DEFINE || len(a.Lhs) != 2 || len(a.Rhs) != 1 {
		return nil
	}
	c, ok := ast.Unparen(a.Rhs[0]).(*ast.CallExpr)
	if !ok || !h.t.httpJSONCalls().calls[c] {
		return nil
	}
	e := ast.Unparen(c.Args[0])
	if u, ok := e.(*ast.UnaryExpr); ok && u.Op == token.AND {
		e = ast.Unparen(u.X)
	}
	if id, ok := e.(*ast.Ident); !ok || h.root(id) == nil {
		return nil
	}
	return ast.Unparen(c.Args[0])
}

// marshal matches b, err := json.Marshal(e). The goroutine of the reads does what
// it reads.
func (h *sysHTTPHandler) marshal(s *ast.AssignStmt) bool {
	if h.reads.marshal(s) == nil {
		return false
	}
	b, _ := s.Lhs[0].(*ast.Ident)
	if b == nil || b.Name != "_" && h.t.info.Defs[b] == nil || !h.setErr(s, s.Lhs[1], s.Rhs[0].(*ast.CallExpr)) {
		return false
	}
	if b.Name != "_" {
		h.bytes[h.t.info.Defs[b]] = true
	}
	return true
}

// marshalReads does the reads of json.Marshal(e).
func (sf *sysFunc) marshalReads(e ast.Expr) {
	ty := sf.t.info.TypeOf(e)
	x := e
	if u, ok := e.(*ast.UnaryExpr); ok {
		x = ast.Unparen(u.X)
	}
	v := sf.t.info.Uses[x.(*ast.Ident)]
	if !sf.flat(v) {
		// One value: a read of a part is a read of it.
		sf.jsonValue(sf.expr(x), v.Type(), e)
		return
	}
	base := sf.local(v)
	if _, ptr := types.Unalias(ty).(*types.Pointer); ptr {
		sf.jsonNode(base, ty, e)
		return
	}
	// The call copies the struct: it reads each field.
	st := sysStruct(ty)
	if sf.jsonCopy(base, st, e); jsonHasLock(st) {
		sf.errorf(e, "json.Marshal of a struct with a lock in it (use a pointer)")
	}
	sf.jsonStruct(base, st, e)
}

func jsonHasLock(st *types.Struct) bool {
	for i := 0; i < st.NumFields(); i++ {
		ty := st.Field(i).Type()
		if sysSync(types.Unalias(ty)) || sysAtomic(ty) {
			return true
		}
		if in, ok := ty.Underlying().(*types.Struct); ok && jsonHasLock(in) {
			return true
		}
	}
	return false
}

// jsonCopy reads all the fields of a struct.
func (sf *sysFunc) jsonCopy(base int, st *types.Struct, at ast.Node) {
	for i := 0; i < st.NumFields(); i++ {
		ty := st.Field(i).Type()
		switch sf.fieldKind(ty) {
		case "cell":
			sf.jsonLoad(base, at)
		case "struct":
			sf.jsonCopy(base, sysStruct(ty), at)
		}
		base += sf.fieldWidth(ty)
	}
}

// jsonNode does the reads for a pointer whose locals start at base. A nil one
// gives the text null, with no read.
func (sf *sysFunc) jsonNode(base int, ty types.Type, at ast.Node) {
	st, end := sysStruct(ty), sf.newLabel()
	k, _ := ptrSlot(st)
	sf.jz(at, fmt.Sprintf("(.var %d)", base+k), end)
	el := types.Unalias(types.Unalias(ty).(*types.Pointer).Elem())
	unlock := ""
	if m, i := sf.t.jsonMethod(el); m != nil {
		slot := base
		for j := range i {
			slot += sf.fieldWidth(st.Field(j).Type())
		}
		name := ast.Unparen(m.Body.List[1].(*ast.ExprStmt).X.(*ast.CallExpr).Fun).(*ast.SelectorExpr).Sel.Name
		lock, un := ".lock", ".unlock"
		if sf.kind(st.Field(i).Type()) == "rwmutex" {
			lock, un = "."+rwMutexOp(name), "."+rwMutexOp("Unlock")
			if name == "RLock" {
				un = "." + rwMutexOp("RUnlock")
			}
		}
		sf.emit(at, fmt.Sprintf("%s (.var %d)", lock, slot))
		unlock = fmt.Sprintf("%s (.var %d)", un, slot)
	}
	sf.jsonStruct(base, st, at)
	if unlock != "" {
		sf.emit(at, unlock)
	}
	sf.setLabel(end)
}

// jsonLoad reads the cell of the local. All these reads have one local: the
// values would only make more states.
func (sf *sysFunc) jsonLoad(cell int, at ast.Node) string {
	if sf.jsonTmp == 0 {
		sf.jsonTmp = sf.tmp()
	}
	sf.emit(at, fmt.Sprintf(".load %d (.var %d) false", sf.jsonTmp, cell))
	return fmt.Sprintf("(.var %d)", sf.jsonTmp)
}

// jsonStruct reads the fields that json.Marshal reads, for a struct whose locals
// start at base.
func (sf *sysFunc) jsonStruct(base int, st *types.Struct, at ast.Node) {
	for i := 0; i < st.NumFields(); i++ {
		ty := st.Field(i).Type()
		if jsonField(st, i) {
			switch sf.fieldKind(ty) {
			case "cell":
				sf.jsonValue(sf.jsonLoad(base, at), ty, at)
			case "struct":
				if len(jsonHooksOf(ty)) != 0 {
					sf.jsonCopy(base, sysStruct(ty), at) // its method gets a copy
				} else {
					sf.jsonStruct(base, sysStruct(ty), at)
				}
			default:
				if _, ptr := types.Unalias(ty).(*types.Pointer); ptr {
					break // nil: see jsonReads
				}
				sf.errorf(at, "json.Marshal of the field "+st.Field(i).Name())
			}
		}
		base += sf.fieldWidth(ty)
	}
}

// jsonValue does the reads through the value v: those of a node of each map of
// pointers in it. One node, any of them, stands for all, as one request does.
func (sf *sysFunc) jsonValue(v string, ty types.Type, at ast.Node) {
	if sysMapPtr(ty) {
		el := ty.Underlying().(*types.Map).Elem()
		base := sf.nlocals
		sf.nlocals += sf.width(el)
		sf.entryOf(base, sf.width(el), v, at)
		sf.jsonNode(base, el, at)
		return
	}
	if st, ok := ty.Underlying().(*types.Struct); ok {
		for i := 0; i < st.NumFields(); i++ {
			if jsonField(st, i) {
				sf.jsonValue(fmt.Sprintf("(.index %s (.lit %d))", v, i), st.Field(i).Type(), at)
			}
		}
	}
}
