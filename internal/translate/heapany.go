package translate

import (
	"go/ast"
	"go/types"
)

// An any in a node of the heap (#1566).
//
//	//lean:heap
//	type node struct {
//		value any
//		next  *node
//	}
//
// The heap has a value for the any, as for an int. A value of type any can have memory in
// it: with n.value = S{xs: xs}, a later xs[0] = 1 changes what n.value gives. For a field
// of a struct in the value model, the pairs of names follow that, and they do not follow
// what is in the heap.
//
// So in a program with such a node, the code that go2lean translates never puts memory
// in an any and never takes it out: toAny and probeOf reject a type that can hold memory
// (anyMemory). Then it cannot write the memory in an any either, also if a caller out of
// the program puts it there, and the any is a value for as long as the code runs.
//
// The program is the package and the packages that it imports. Another package P can
// import two that do not know of each other, one with the node and one that puts memory
// in an any. The second one has no such errors, so checkHeapAny rejects a use in P of a
// function of it that can give P an any (givesAnyBack). A function that only gets one is
// no problem: it cannot write memory in an any, because a write through a value that an
// assertion gives is an error in each package. A //lean:trusted function can do that, and
// is an error here.
//
// Code that is left out of the model has none of these errors. It can put memory in the any of
// a node that it gets, but not in one that a package-level variable reaches (checkNodeAnyVar).

// anyMemory tells if a value of type ty in an any can have memory that something else
// has too, or can run a method on it. An any in it is none: the rule holds for what that
// one has.
func anyMemory(ty types.Type) bool {
	if isAny(ty) {
		return false
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return false
	case *types.Array:
		return anyMemory(u.Elem())
	case *types.Struct:
		for i := range u.NumFields() {
			if anyMemory(u.Field(i).Type()) {
				return true
			}
		}
		return false
	}
	return true // a slice, a map, a pointer, an error or another interface, a function, a channel
}

// heapAny gives the name of a node type of the program that has an any in it, or "".
func (t *translator) heapAny() string {
	if t.heapAnyKnown {
		return t.heapAnyType
	}
	t.heapAnyKnown = true
	t.heapAnyType = t.ownHeapAny()
	seen := map[*types.Package]bool{}
	var visit func(p *types.Package)
	visit = func(p *types.Package) {
		for _, q := range p.Imports() {
			if t.heapAnyType != "" || seen[q] || !t.isDep(q) {
				continue
			}
			seen[q] = true
			t.heapAnyType = t.depFactsOf(q).heapAny
			visit(q)
		}
	}
	visit(t.pkg)
	return t.heapAnyType
}

// ownHeapAny is heapAny for the package alone.
func (t *translator) ownHeapAny() string {
	scope := t.pkg.Scope()
	for _, name := range scope.Names() {
		tn, ok := scope.Lookup(name).(*types.TypeName)
		if !ok || tn.IsAlias() || heapNamed(tn.Type()) == nil {
			continue
		}
		if holdsAny(tn.Type().Underlying()) {
			return t.pkg.Name() + "." + name
		}
	}
	return ""
}

// anyKeepsNoMemory rejects at if it puts a value of type ty in an any, or takes one out,
// in a program with an any in a node, and ty can hold memory. It gives false for an error.
func (f *funcCtx) anyKeepsNoMemory(at ast.Node, ty types.Type) bool {
	t := f.t
	if ty == nil || !anyMemory(ty) || t.heapAny() == "" {
		return true
	}
	shown := types.TypeString(ty, t.qualifier)
	t.unsupportedFix(at, "a type that can hold memory in an any, in a program with an any in a //lean:heap node",
		"the type "+shown+" in an any: it can hold memory, and the //lean:heap node "+t.heapAny()+" of the program has an any in it. In Go a write to that memory is seen through the node, and the model of the heap does not have it",
		"Put a basic type in the any, or a struct with no slice, map, pointer, interface or function in it.")
	return false
}

// checkNodeAnyVar rejects the package-level variable id, which changes and can reach a node, if
// a node that it reaches has an any in it. A function that is left out of the model, or a
// caller, can put memory in that any, and keep it:
//
//	func Set(b []int) { head.value = S{b} }
//
// A verified function that gets b would then write what head.value has. Its contract does not
// name head, so the caller cannot know that the two share memory. A variable of type any that
// changes is an error for the same reason (stateTypeWhy). A node that comes only from an
// argument is one that the caller sees.
func (t *translator) checkNodeAnyVar(id *ast.Ident, vs *ast.ValueSpec) {
	found := false
	typesIn(t.info.Defs[id].Type(), func(ty types.Type) { found = found || isAny(ty) })
	if !found || t.stateRejected[vs] {
		return
	}
	what := "a package-level variable that a function changes and that can reach a //lean:heap node with an any in it"
	t.unsupportedFix(vs, what,
		what+": "+id.Name+". Code that go2lean leaves out, or a caller, can put memory in the any and keep it, and the model would not see a write to that memory",
		"Give the functions the list or the node as a parameter.")
	t.stateRejected[vs] = true
}

// checkHeapAny rejects what can put memory in an any with no error of its own, in a
// program with an any in a node.
func (f *funcCtx) checkHeapAny() {
	t := f.t
	if t.heapAny() == "" {
		return
	}
	if docHas(f.fd.Doc, "//lean:trusted") {
		if sigHoldsAny(f.sig) {
			t.unsupportedFix(f.fd, "a //lean:trusted function with an any, in a program with an any in a //lean:heap node",
				"the //lean:trusted function "+f.fd.Name.Name+" has an any in its signature, also in a node, and the //lean:heap node "+t.heapAny()+" of the program has an any in it: the function can write memory that the any holds, and the model does not see it",
				"Give the function the value that it needs, and not an any.")
		}
		return
	}
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		o := t.info.Uses[id]
		if o == nil || !t.isDep(o.Pkg()) || t.depFactsOf(o.Pkg()).guardsAny {
			return true
		}
		switch o := o.(type) {
		case *types.Func:
			if !givesAnyBack(o.Type().(*types.Signature)) {
				return true
			}
		case *types.Var:
			if !holdsAny(o.Type()) {
				return true
			}
		default:
			return true
		}
		t.unsupportedFix(id, "an any of a package that can put memory in it, in a program with an any in a //lean:heap node",
			o.Name()+" of package "+o.Pkg().Path()+" can give an any to its caller. That package can put memory in an any, and the //lean:heap node "+t.heapAny()+" of the program has an any in it: in Go a write to that memory is seen through the node, and the model of the heap does not have it",
			"Use a function of that package with no any in its results, and only plain ones in its parameters.")
		return false
	})
}

// givesAnyBack tells if a function with the signature sig can give its caller an any: in a
// result, or through a parameter that is not an any itself, as a *T, a []any or a function.
func givesAnyBack(sig *types.Signature) bool {
	for _, p := range allParams(sig) {
		if !isAny(p.Type()) && holdsAny(p.Type()) {
			return true
		}
	}
	return holdsAny(sig.Results())
}

// sigHoldsAny tells if a parameter, the receiver or a result of sig has an any in it, also
// in a node.
func sigHoldsAny(sig *types.Signature) bool {
	for _, p := range allParams(sig) {
		if holdsAny(p.Type()) {
			return true
		}
	}
	return holdsAny(sig.Results())
}
