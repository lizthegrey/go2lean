package translate

import (
	"fmt"
	"go/ast"
	"go/types"
	"slices"
	"strings"
)

// A generic type marked //lean:heap (issue #1566).
//
// A package with one has two heaps. MemOf T has the store of node T for each generic marked
// type, and a function func F[T any] that uses these nodes runs in HeapM (MemOf T): its
// contract holds for each T. Mem has the rest of the state, as in each package, and the stores
// of each instance that a function with no type parameters uses:
//
//	structure Mem where
//	  world : World := {}
//	  heapnode_1' : Store (node Int64) := default
//
// Such a function calls F[int] through a view of Mem as a MemOf Int64 (Heap.Package, as for the
// state of another package). The rules (checkHeapInstances):
//
//   - A function of MemOf T has exactly the type parameters of the marked types. All the nodes
//     and all the functions of the heap that it uses are at these: MemOf T has no store for a
//     node[int], and none for a node[U].
//   - A function with no type parameters gets to the nodes of an instance only by a call. It does
//     not read or write one itself: node[int] and node[int64] are one type in Lean and two in
//     Go, so the type of an address does not say which store it is in. A call does.
//   - The type argument of such a call has no memory in it (argMemory). A []int in a node would
//     share memory with the caller, and the heap does not follow it. The code of F cannot write
//     the memory in a T: the constraints any, comparable and cmp.Ordered permit no index and no
//     dereference.

// heapInst is an instance of the generic marked types that a function with no type parameters
// uses.
type heapInst struct {
	args *types.TypeList
	at   ast.Node // the first call with it
}

// heapGeneric gives the generic marked type of the package whose type parameters MemOf has, or
// nil: the first one in the order of the names.
func (t *translator) heapGeneric() *types.Named {
	if t.pkg == nil {
		return nil
	}
	for _, tn := range t.markedTypes() {
		if isGenericType(tn) {
			return tn.Type().(*types.Named)
		}
	}
	return nil
}

func isGenericType(tn *types.TypeName) bool {
	n, ok := tn.Type().(*types.Named)
	return ok && n.TypeParams().Len() > 0
}

// memOfName is the Lean name of the heap of the generic marked types.
func (t *translator) memOfName() string {
	if t.pkg.Scope().Lookup("MemOf") != nil {
		return "MemOf'"
	}
	return "MemOf"
}

// memBase is the name of the heap of the function fn, with no arguments: Mem or MemOf.
func (t *translator) memBase(fn *types.Func) string {
	if t.inMemOf(fn) {
		return t.memOfName()
	}
	return t.memName()
}

// memIn is the Lean type of the heap in the function fn: Mem, or (MemOf T).
func (t *translator) memIn(fn *types.Func) string {
	if !t.inMemOf(fn) {
		return t.memName()
	}
	return "(" + t.memOfName() + paramNames(sigTypeParams(fn.Signature())) + ")"
}

// inMemOf tells if the function fn of the package, or a //lean:def, runs in MemOf.
func (t *translator) inMemOf(fn *types.Func) bool {
	if fn == nil || t.genericHeap[fn.Origin()] {
		return fn != nil
	}
	return t.leanDefs[fn] != nil && t.heapGeneric() != nil && sigTypeParams(fn.Signature()).Len() > 0
}

// paramNames gives the Lean names of the type parameters, each with a space before it.
func paramNames(tps *types.TypeParamList) string {
	var b strings.Builder
	for tp := range tps.TypeParams() {
		b.WriteString(" " + typeParamName(tp))
	}
	return b.String()
}

// sigTypeParams gives the type parameters of a function, or of the receiver of a method.
func sigTypeParams(sig *types.Signature) *types.TypeParamList {
	if sig.RecvTypeParams().Len() > 0 {
		return sig.RecvTypeParams()
	}
	return sig.TypeParams()
}

// sameConstraints tells if two lists of type parameters have the same length and the same
// constraints, in order.
func sameConstraints(a, b *types.TypeParamList) bool {
	if a.Len() != b.Len() {
		return false
	}
	for i := range a.Len() {
		if !types.Identical(a.At(i).Constraint(), b.At(i).Constraint()) {
			return false
		}
	}
	return true
}

// checkHeapParams checks the type parameters of the marked type s: all the generic marked
// types of a package have the same.
func (t *translator) checkHeapParams(s *ast.TypeSpec, obj *types.TypeName) {
	if !isGenericType(obj) {
		return
	}
	g, n := t.heapGeneric(), obj.Type().(*types.Named)
	for tp := range n.TypeParams().TypeParams() {
		if isIntegerUnion(tp) {
			t.heapNeeds(s, "//lean:heap on a generic type with a union constraint")
			return
		}
	}
	if !sameConstraints(n.TypeParams(), g.TypeParams()) {
		t.heapNeeds(s, "the generic //lean:heap types "+g.Obj().Name()+" and "+obj.Name()+" with different type parameters (one heap has the nodes of both)")
	}
}

// genericNode tells if ty is a pointer to a generic marked type.
func genericNode(ty types.Type) bool {
	n := heapPtrElem(ty)
	return n != nil && n.TypeArgs().Len() > 0
}

// findGenericHeap finds the functions that run in MemOf: those of the heap with type
// parameters that use a generic node, or call a function that does.
func (t *translator) findGenericHeap(funcs []*ast.FuncDecl) {
	t.genericHeap = map[*types.Func]bool{}
	if t.heapGeneric() == nil {
		return
	}
	for changed := true; changed; {
		changed = false
		for _, fd := range funcs {
			fn := t.funcObj(fd)
			if t.genericHeap[fn] || !t.heapFuncs[fn] || sigTypeParams(fn.Signature()).Len() == 0 {
				continue
			}
			if t.usesGenericNode(fd, true) != nil {
				t.genericHeap[fn] = true
				changed = true
			}
		}
	}
}

// usesGenericNode gives a place in fd that reads, writes or makes a generic node, or with
// calls also one that names a function of MemOf, or nil.
func (t *translator) usesGenericNode(fd *ast.FuncDecl, calls bool) (at ast.Node) {
	if fd.Body == nil {
		return nil
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if at != nil {
			return false
		}
		found := false
		switch n := n.(type) {
		case *ast.SelectorExpr:
			sel, ok := t.info.Selections[n]
			found = ok && sel.Kind() == types.FieldVal && genericNode(t.typeOf(n.X))
		case *ast.StarExpr:
			found = genericNode(t.typeOf(n.X))
		case *ast.CompositeLit:
			ty := t.info.Types[n].Type
			found = ty != nil && (genericNode(ty) || genericNode(types.NewPointer(ty)))
		case *ast.CallExpr:
			found = isBuiltinCall(t.info, n, "new") && genericNode(t.typeOf(n))
		case *ast.Ident:
			fn, ok := t.info.Uses[n].(*types.Func)
			found = calls && ok && t.genericHeap[fn.Origin()]
		}
		if found {
			at = n
		}
		return at == nil
	})
	return at
}

// calleeArgs gives the type arguments of the use id of the function fn: those of the receiver
// for a method.
func (t *translator) calleeArgs(id *ast.Ident, fn *types.Func) *types.TypeList {
	if fn.Signature().Recv() == nil {
		return t.info.Instances[id].TypeArgs
	}
	if n := recvNamed(fn.Signature()); n != nil {
		return n.TypeArgs()
	}
	return nil
}

func sameTypes(a, b *types.TypeList) bool {
	if a.Len() != b.Len() {
		return false
	}
	for i := range a.Len() {
		if !types.Identical(a.At(i), b.At(i)) {
			return false
		}
	}
	return true
}

// findHeapInsts finds the instances that the functions with no type parameters use.
func (t *translator) findHeapInsts(funcs []*ast.FuncDecl) {
	t.heapInsts = nil
	for _, fd := range funcs {
		fn := t.funcObj(fd)
		if t.scope.dropped[fn] || !t.heapFuncs[fn] || t.genericHeap[fn] || fd.Body == nil {
			continue
		}
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			id, ok := n.(*ast.Ident)
			if !ok {
				return true
			}
			callee, ok := t.info.Uses[id].(*types.Func)
			if !ok || !t.genericHeap[callee.Origin()] {
				return true
			}
			args := t.calleeArgs(id, callee)
			if args.Len() > 0 && t.badInst(args) == "" && t.heapInst(args) < 0 {
				t.heapInsts = append(t.heapInsts, heapInst{args, id})
			}
			return true
		})
	}
}

// heapInst gives the index of the instance with the type arguments args, or -1.
func (t *translator) heapInst(args *types.TypeList) int {
	return slices.IndexFunc(t.heapInsts, func(i heapInst) bool { return sameTypes(i.args, args) })
}

// instField is the field of Mem with the store of tn for the instance i. No Go name has a '.
func instField(tn *types.TypeName, i int) string {
	return fmt.Sprintf("%s_%d'", storeField(tn), i+1)
}

func instView(i int) string { return fmt.Sprintf("instance%d'", i+1) }

// badInst says why a function with no type parameters cannot use the instance with these type
// arguments, or gives "".
func (t *translator) badInst(args *types.TypeList) string {
	for a := range args.Types() {
		if argMemory(a) {
			return "the type argument " + types.TypeString(a, t.qualifier) + ", which can hold memory (the nodes would share it with the caller, and the heap does not follow it)"
		}
	}
	return ""
}

// argMemory tells if a value of type ty can hold memory that something else has too, or a value
// with a method that go2lean does not know.
func argMemory(ty types.Type) bool {
	if isTypeParam(ty) {
		return true
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return u.Kind() == types.UnsafePointer
	case *types.Array:
		return argMemory(u.Elem())
	case *types.Struct:
		for f := range u.Fields() {
			if argMemory(f.Type()) {
				return true
			}
		}
		return false
	}
	return true
}

// memOfDecl gives MemOf: the world and the stores of the generic marked types.
func (t *translator) memOfDecl(heaps []*types.TypeName) string {
	g := t.heapGeneric()
	if g == nil || len(heaps) == 0 {
		return ""
	}
	mem := t.memOfName()
	ps := t.typeParamBinders(g, nil)
	names, insts, _ := strings.Cut(strings.TrimPrefix(ps, " ("), ")")
	bind := " {" + names + "}" + insts
	args := paramNames(g.TypeParams())
	memTy := "(" + mem + args + ")"
	full := func(name string) string { return "(" + name + args + ")" }

	var b strings.Builder
	fmt.Fprintf(&b, "\n/-- The heap of the functions that use the generic types marked `//lean:heap`: the world\nof the inputs, and one store for each of these types. -/\nstructure %s%s where\n  world : World := {}\n", mem, ps)
	for _, tn := range heaps {
		fmt.Fprintf(&b, "  %s : Store %s := default\n", storeField(tn), heapStoreArgs(t.typeRef(tn.Name()), tn, full))
	}
	b.WriteString("  deriving Inhabited\n\n")
	b.WriteString(memInstances(mem, bind, memTy))
	for _, tn := range heaps {
		b.WriteString(storeInstances(t.typeRef(tn.Name()), tn, mem, bind, memTy, full))
	}
	if len(t.outsideCalls) > 0 {
		fmt.Fprintf(&b, "\n/-- The state of a generic function after code of the caller ran, as `%s.unknown`. -/\nopaque %s.unknown%s (tick : Nat) (h : %s) : %s := h\n", t.memName(), mem, bind, memTy, memTy)
	}
	return b.String()
}

// memInstances gives the instance of HasWorld of a heap, with its lemmas.
func memInstances(mem, bind, memTy string) string {
	return fmt.Sprintf("instance%s : HasWorld %s := ⟨%s.world, fun h w => { h with world := w }, fun _ _ => rfl⟩\n", bind, memTy, mem) +
		fmt.Sprintf("@[simp, go_simp, heap_simp] theorem %s.world_eq%s (h : %s) : HasWorld.world h = h.world := rfl\n", mem, bind, memTy) +
		fmt.Sprintf("@[simp, go_simp, heap_simp] theorem %s.setWorld_eq%s (h : %s) (w : World) :\n    HasWorld.setWorld h w = { h with world := w } := rfl\n", mem, bind, memTy)
}

// storeInstances gives the instance of HasStore of the marked type tn with the Lean name n in a
// heap, with its lemmas. full adds the type arguments to a name.
func storeInstances(n string, tn *types.TypeName, mem, bind, memTy string, full func(string) string) string {
	var b strings.Builder
	fld, tag, store := storeField(tn), HeapTag(tn), heapStoreArgs(n, tn, full)
	if tag != "" {
		fmt.Fprintf(&b, "\ninstance%s : RefTo %s %s := ⟨⟩", bind, full(n+tag), full(n))
	}
	fmt.Fprintf(&b, "\ninstance%s : HasStore %s %s := ⟨%s.%s, fun h s => { h with %s := s }, fun _ _ => rfl⟩\n", bind, memTy, store, mem, fld, fld)
	fmt.Fprintf(&b, "@[simp, go_simp, heap_simp] theorem %s.store_%s%s (h : %s) : HasStore.store (α := %s) h = h.%s := rfl\n", mem, tn.Name(), bind, memTy, full(n+tag), fld)
	fmt.Fprintf(&b, "@[simp, go_simp, heap_simp] theorem %s.setStore_%s%s (h : %s) (s : Store %s) :\n    HasStore.setStore h s = { h with %s := s } := rfl\n", mem, tn.Name(), bind, memTy, store, fld)
	return b.String()
}

// instArgs gives the Lean type arguments of the instance i, each with a space before it.
func (t *translator) instArgs(i int) string {
	var b strings.Builder
	for a := range t.heapInsts[i].args.Types() {
		b.WriteString(" " + atom(t.leanType(a, t.heapInsts[i].at)))
	}
	return b.String()
}

// instFields gives the fields of Mem for the stores of the instances, and adds them to own, the
// slots that the view of another package has (packageFields).
func (t *translator) instFields(own map[packageSlot]string) string {
	var b strings.Builder
	for i := range t.heapInsts {
		args := t.instArgs(i)
		for _, tn := range t.genericStores {
			own[packageSlot{t.opts.PkgPath, instField(tn, i)}] = instField(tn, i)
			fmt.Fprintf(&b, "  %s : Store %s := default\n", instField(tn, i), heapStoreArgs(t.typeRef(tn.Name()), tn, func(n string) string { return "(" + n + args + ")" }))
		}
	}
	return b.String()
}

// instViews gives the view of Mem as a MemOf for each instance.
func (t *translator) instViews() string {
	var b strings.Builder
	mem := t.memName()
	for i := range t.heapInsts {
		get, put := []string{"world := h.world"}, []string{"world := s.world"}
		for _, tn := range t.genericStores {
			get = append(get, storeField(tn)+" := h."+instField(tn, i))
			put = append(put, instField(tn, i)+" := s."+storeField(tn))
		}
		fmt.Fprintf(&b, "\n@[go_simp, heap_simp] def %s.%s : Heap.Package %s (%s%s) where\n", mem, instView(i), mem, t.memOfName(), t.instArgs(i))
		fmt.Fprintf(&b, "  get h := { %s }\n", strings.Join(get, ", "))
		fmt.Fprintf(&b, "  put h s := { h with %s }\n", strings.Join(put, ", "))
		b.WriteString("  get_put _ _ := rfl\n  put_get _ := rfl\n  put_put _ _ _ := rfl\n  world_get _ := rfl\n")
	}
	return b.String()
}

// liftInstance gives the call term of the function fn of MemOf in a function of Mem.
func (f *funcCtx) liftInstance(c *ast.CallExpr, fn *types.Func, term string) string {
	t := f.t
	if !t.genericHeap[fn.Origin()] || f.fd != nil && t.genericHeap[t.funcObj(f.fd)] {
		return term
	}
	i := -1
	if id := calleeIdent(c); id != nil {
		args := t.calleeArgs(id, fn)
		if t.badInst(args) != "" {
			return "sorry" // checkInstanceUser gives the error
		}
		i = t.heapInst(args)
	}
	if i < 0 {
		return t.heapNeeds(c, "this form of a call of a function of a generic //lean:heap type")
	}
	if !f.heap || f.pure || f.lit != nil {
		return t.heapNeeds(c, "a call of a function of a generic //lean:heap type outside the statements of a function")
	}
	term = "Heap.liftPackage _root_." + t.names().Namespace + "." + t.memName() + "." + instView(i) + " " + atom(term)
	if e := t.heapEff[fn.Origin()]; e != nil && e.open {
		// The code of the caller that fn runs can write all of Mem, and fn has only MemOf.
		term = "Heap.outside " + t.memName() + ".unknown (do return (← " + term + "))"
	}
	return term
}

// checkHeapInstances checks a function that uses the heap of a package with a generic marked
// type.
func (t *translator) checkHeapInstances(fd *ast.FuncDecl) {
	g := t.heapGeneric()
	fn := t.funcObj(fd)
	if g == nil || !t.heapFuncs[fn] || fd.Body == nil {
		return
	}
	if !t.genericHeap[fn] {
		t.checkInstanceUser(fd)
		return
	}
	own := sigTypeParams(fn.Signature())
	name := g.Obj().Name()
	switch {
	case !sameConstraints(own, g.TypeParams()):
		t.heapNeeds(fd.Name, "a function that uses the generic //lean:heap type "+name+" and has other type parameters than it (they must have the same constraints and the same order)")
		return
	case docHas(fd.Doc, "//lean:trusted"):
		t.heapNeeds(fd.Name, "a //lean:trusted function that uses the generic //lean:heap type "+name)
		return
	}
	atOwn := func(args *types.TypeList) bool {
		return args.Len() == own.Len() && inOrder(args, own)
	}
	// other gives a marked type in ty that is not at the type parameters of the function.
	other := func(ty types.Type) (out types.Type) {
		if ty == nil {
			return nil
		}
		typesIn(ty, func(ty types.Type) {
			if n := heapNamed(ty); n != nil && !atOwn(n.TypeArgs()) {
				out = n
			}
		})
		return out
	}
	bad := false
	reject := func(at ast.Node, what string) {
		if !bad {
			bad = true
			t.heapNeeds(at, what+" in a function that uses the generic //lean:heap type "+name+" at its own type parameters (its heap has only the nodes at these)")
		}
	}
	ast.Inspect(fd, func(n ast.Node) bool {
		if n == nil || bad {
			return false
		}
		id, ok := n.(*ast.Ident)
		if ok {
			if _, ok := t.info.ObjectOf(id).(*types.TypeName); ok {
				return true // node in node[T] is the type with no arguments
			}
		}
		if e, isExpr := n.(ast.Expr); isExpr {
			if ty := other(t.info.Types[e].Type); ty != nil {
				reject(e, "the //lean:heap type "+types.TypeString(ty, t.qualifier))
				return false
			}
		}
		if !ok {
			return true
		}
		if t.stateIdent(id) != nil {
			reject(id, "the package-level variable "+id.Name+", which a function changes,")
			return true
		}
		switch o := t.info.ObjectOf(id).(type) {
		case *types.Var:
			if ty := other(o.Type()); ty != nil {
				reject(id, "the //lean:heap type "+types.TypeString(ty, t.qualifier))
			}
		case *types.Func:
			if t.info.Uses[id] != nil && t.usesHeap(o) && (!t.genericHeap[o.Origin()] || !atOwn(t.calleeArgs(id, o))) {
				reject(id, "the function "+o.Name()+" of another heap")
			}
		}
		return true
	})
}

// inOrder tells if the type arguments are the type parameters, in order.
func inOrder(args *types.TypeList, own *types.TypeParamList) bool {
	for i := range args.Len() {
		if !types.Identical(args.At(i), own.At(i)) {
			return false
		}
	}
	return true
}

// checkInstanceUser checks a function that does not run in MemOf: it uses the generic nodes
// only by calls, with type arguments that hold no memory.
func (t *translator) checkInstanceUser(fd *ast.FuncDecl) {
	if at := t.usesGenericNode(fd, false); at != nil {
		t.heapNeeds(at, "a read, a write or a new node of a generic //lean:heap type in a function with no type parameters (call a function or a method that has them)")
		return
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		fn, ok := t.info.Uses[id].(*types.Func)
		if !ok || !t.genericHeap[fn.Origin()] {
			return true
		}
		if docHas(fd.Doc, "//lean:trusted") {
			t.heapNeeds(id, "a call of "+fn.Name()+", which uses a generic //lean:heap type, in a //lean:trusted function")
			return true
		}
		if why := t.badInst(t.calleeArgs(id, fn)); why != "" {
			t.heapNeeds(id, "a call of "+fn.Name()+", which uses a generic //lean:heap type, with "+why)
		}
		return true
	})
}

// noNodeRead says why the contract of the function fn cannot read the node of a pointer of type
// ty, or gives "": Mem does not tell which store a node[int] is in.
func (t *translator) noNodeRead(fn *types.Func, ty types.Type) string {
	if !genericNode(ty) || t.inMemOf(fn) {
		return ""
	}
	return "the contract reads a node of a generic //lean:heap type, and the function has no type parameters or does not use the node: only the contract of a function that runs in the heap of these nodes can read one"
}

// tagParams are the type parameters of the tag of a marked type (HeapTag): " (T : Type)", or "".
func tagParams(obj *types.TypeName) string {
	if !isGenericType(obj) {
		return ""
	}
	return " (" + strings.TrimPrefix(paramNames(obj.Type().(*types.Named).TypeParams()), " ") + " : Type)"
}

// storeOf is a store of a heap: the marked type and the field.
type storeOf struct {
	tn    *types.TypeName
	field string
}

// storesOf gives the stores of the heap of the function fn, and the package-level variables in
// it. A write of a node[T] counts for each instance: heapEffect knows only the type.
func (t *translator) storesOf(fn *types.Func) (stores []storeOf, vars []types.Object) {
	if t.inMemOf(fn) {
		for _, tn := range t.genericStores {
			stores = append(stores, storeOf{tn, storeField(tn)})
		}
		return stores, nil
	}
	for _, tn := range t.heapStores {
		stores = append(stores, storeOf{tn, storeField(tn)})
	}
	for i := range t.heapInsts {
		for _, tn := range t.genericStores {
			stores = append(stores, storeOf{tn, instField(tn, i)})
		}
	}
	return stores, t.stateFields()
}
