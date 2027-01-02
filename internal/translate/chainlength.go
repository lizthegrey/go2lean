package translate

import (
	"fmt"
	"go/types"
	"strings"
)

// selfPointers gives the fields of the struct type named that are a pointer to the same type:
// next of a list, and l and r of a tree. For a generic type, that is one with its own type
// parameters (*node[T] in node[T]).
func selfPointers(named *types.Named) []string {
	named = named.Origin()
	st, ok := named.Underlying().(*types.Struct)
	if !ok {
		return nil
	}
	var out []string
	for f := range st.Fields() {
		p, ok := types.Unalias(f.Type()).(*types.Pointer)
		if !ok {
			continue
		}
		n, ok := types.Unalias(p.Elem()).(*types.Named)
		if !ok || n.Obj() != named.Obj() {
			continue
		}
		own := true
		for i := range n.TypeArgs().Len() {
			own = own && types.Identical(n.TypeArgs().At(i), named.TypeParams().At(i))
		}
		if own {
			out = append(out, f.Name())
		}
	}
	return out
}

// selfFields gives the fields of the struct type named that length(p) follows: selfPointers, and
// the slices of the struct itself (rawFields).
func selfFields(named *types.Named) (pointers []string, slices []*types.Var) {
	named = named.Origin()
	st, ok := named.Underlying().(*types.Struct)
	if !ok {
		return nil, nil
	}
	for f := range st.Fields() {
		switch f.Name() {
		case "chainLength", "chainLength_none", "chainLength_some", "chainLength_elem", "chainLength_elem_ptr":
			return nil, nil // Lean has a function with the name of each field
		}
	}
	return selfPointers(named), rawFields(named)
}

// hasLength tells if length(p) has a meaning for a pointer to named.
func hasLength(named *types.Named) bool {
	pointers, slices := selfFields(named)
	return len(pointers)+len(slices) > 0
}

// chainLength gives the definition of length(p) in a contract, for the struct obj with the
// fields that point to it: the number of nodes of a list or a tree. In the value model each
// pointer is the one owner of its node, so there is no cycle, and each node has a smaller length
// than the one that points to it. The nodes in a slice of the struct itself count too: the
// function sums over the array of the slice. The variables are x' and c', as a Go type can be n.
// tparams are the binders of a generic type.
func (t *translator) chainLength(obj *types.TypeName, tparams string) string {
	pointers, slices := selfFields(obj.Type().(*types.Named))
	if len(pointers)+len(slices) == 0 {
		return ""
	}
	n, ty, binders := leanName(obj.Name()), leanName(obj.Name()), ""
	if tparams != "" {
		var names []string
		for p := range obj.Type().(*types.Named).TypeParams().TypeParams() {
			names = append(names, typeParamName(p))
		}
		ty = "(" + n + " " + strings.Join(names, " ") + ")"
		// The type is known from the argument.
		of := strings.Join(names, " ")
		binders = strings.Replace(tparams, "("+of+" : Type)", "{"+of+" : Type}", 1)
		binders = strings.TrimRight(binders, " ")
	}
	// def is the sum in the definition, and sum the one in the lemma. The definition has the
	// proof that each element is in the array (attach), so that Lean sees that it ends.
	var def, sum, by, fields []string
	nodes, nodesPtr := false, false // a field []T, a field *[]T
	for _, f := range pointers {
		call := fmt.Sprintf("%s.chainLength x'.%s", n, leanField(f))
		def, sum = append(def, call), append(sum, call)
		by = append(by, "simp; omega")
		fields = append(fields, "`"+f+"`")
	}
	for _, f := range slices {
		array := "x'." + rawName(f.Name())
		in := "have := _root_.Array.sizeOf_lt_of_mem c'.2; simp at this ⊢; omega"
		_, ptr := types.Unalias(f.Type()).(*types.Pointer)
		if ptr {
			array = "(" + array + ".getD #[])"
			in = "have := Go2Lean.Slice.sizeOf_lt_of_mem_getD c'.2; simp at this ⊢; omega"
		}
		c, fn := "c'.1", n+".chainLength"
		if !elemIsPointer(f) {
			c, fn = "(some c'.1)", "("+fn+" ∘ some)"
			nodes, nodesPtr = nodes || !ptr, nodesPtr || ptr
		}
		def = append(def, fmt.Sprintf("(%s.attach.map fun c' => %s.chainLength %s).sum", array, n, c))
		sum = append(sum, fmt.Sprintf("(%s.map %s).sum", array, fn))
		by = append(by, in)
		fields = append(fields, "`"+f.Name()+"`")
	}
	what := "from `p`, along " + strings.Join(fields, " and ")
	if len(fields) == 1 && len(slices) == 0 {
		what = "in the chain from `p`, along " + fields[0]
	}
	var b strings.Builder
	fmt.Fprintf(&b, "\n/-- The number of nodes %s: `length(p)` in a contract. -/\n", what)
	fmt.Fprintf(&b, "def %s.chainLength%s : Option %s → Nat\n  | none => 0\n  | some x' => %s + 1\n", n, binders, ty, strings.Join(def, " + "))
	b.WriteString("termination_by p => sizeOf p\ndecreasing_by")
	switch {
	case len(by) == 1:
		b.WriteString(" cases x'; " + by[0] + "\n")
	case len(slices) == 0:
		b.WriteString(" all_goals (cases x'; simp; omega)\n")
	default:
		b.WriteString("\n")
		for _, p := range by {
			b.WriteString("  · cases x'; " + p + "\n")
		}
	}
	none := "none"
	if tparams != "" {
		none = "(none : Option " + ty + ")"
	}
	fmt.Fprintf(&b, "\n@[simp, go_simp] theorem %s.chainLength_none%s : %s.chainLength %s = 0 := by\n  rw [%s.chainLength]\n", n, binders, n, none, n)
	proof := ""
	if len(slices) > 0 {
		proof = "  simp only [_root_.Array.map_attach_eq_pmap, _root_.Array.pmap_eq_map]\n"
		if nodes || nodesPtr {
			proof += "  rfl\n" // the composition with some
		}
	}
	fmt.Fprintf(&b, "\n@[simp, go_simp] theorem %s.chainLength_some%s (x' : %s) :\n    %s.chainLength (some x') = %s + 1 := by\n  rw [%s.chainLength]\n%s", n, binders, strings.Trim(ty, "()"), n, strings.Join(sum, " + "), n, proof)
	// simp writes the length of an element of a slice of nodes as its sum (chainLength_some), which
	// Slice.ofArray_le_sum_some does not have.
	parts := func(elem string) string { return strings.ReplaceAll(strings.Join(sum, " + "), "x'", elem) }
	if nodes {
		elem, all := "(Go2Lean.Slice.ofArray a').data[i']!", fmt.Sprintf("(a'.map (%s.chainLength ∘ some)).sum", n)
		fmt.Fprintf(&b, "\n/-- A node in a slice has no more nodes than all the nodes of the slice. -/\ntheorem %s.chainLength_elem%s (a' : _root_.Array %s) (i' : _root_.Nat) (h' : i' < (Go2Lean.Slice.ofArray a').data.size) :\n    %s + 1 ≤ %s := by\n  rw [← %s.chainLength_some]\n  exact Go2Lean.Slice.ofArray_le_sum_some a' %s.chainLength i' h'\n",
			n, binders, ty, parts(elem), all, n, n)
		fmt.Fprintf(&b, "grind_pattern %s.chainLength_elem => %s, %s\n", n, elem, all)
	}
	if nodesPtr {
		elem, all := "s'.data[i']!", fmt.Sprintf("((a'.getD #[]).map (%s.chainLength ∘ some)).sum", n)
		fmt.Fprintf(&b, "\n/-- The same for a pointer to the slice. -/\ntheorem %s.chainLength_elem_ptr%s (a' : _root_.Option (_root_.Array %s)) (s' : Go2Lean.Slice %s) (i' : _root_.Nat)\n    (hs' : a'.map Go2Lean.Slice.ofArray = some s') (h' : i' < s'.data.size) :\n    %s + 1 ≤ %s := by\n  rw [← %s.chainLength_some]\n  exact Go2Lean.Slice.ofArray_le_sum_ptr_some a' s' %s.chainLength i' hs' h'\n",
			n, binders, ty, ty, parts(elem), all, n, n)
		fmt.Fprintf(&b, "grind_pattern %s.chainLength_elem_ptr => a'.map Go2Lean.Slice.ofArray, %s, %s\n", n, elem, all)
	}
	return b.String()
}

// elemIsPointer tells if the elements of the slice in the field f of rawFields are pointers.
func elemIsPointer(f *types.Var) bool {
	ty := types.Unalias(f.Type())
	if p, ok := ty.(*types.Pointer); ok {
		ty = types.Unalias(p.Elem())
	}
	_, ok := types.Unalias(ty.Underlying().(*types.Slice).Elem()).(*types.Pointer)
	return ok
}
