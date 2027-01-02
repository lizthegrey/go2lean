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
		switch f.Name() {
		case "chainLength", "chainLength_none", "chainLength_some":
			return nil // Lean has a function with the name of each field
		}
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

// chainLength gives the definition of length(p) in a contract, for the struct obj with the
// fields self that point to it: the number of nodes of a list or a tree. In the value model
// each pointer is the one owner of its node, so there is no cycle, and each node has a smaller
// length than the one that points to it. The variable is x', as a Go type can be n.
// tparams are the binders of a generic type.
func (t *translator) chainLength(obj *types.TypeName, self []string, tparams string) string {
	if len(self) == 0 {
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
	var calls, fields []string
	for _, f := range self {
		calls = append(calls, fmt.Sprintf("%s.chainLength x'.%s", n, leanField(f)))
		fields = append(fields, "`"+f+"`")
	}
	sum := strings.Join(calls, " + ") + " + 1"
	what, by := "in the chain from `p`, along "+fields[0], "cases x'; simp; omega"
	if len(self) > 1 {
		what, by = "from `p`, along "+strings.Join(fields, " and "), "all_goals (cases x'; simp; omega)"
	}
	var b strings.Builder
	fmt.Fprintf(&b, "\n/-- The number of nodes %s: `length(p)` in a contract. -/\n", what)
	fmt.Fprintf(&b, "def %s.chainLength%s : Option %s → Nat\n  | none => 0\n  | some x' => %s\n", n, binders, ty, sum)
	b.WriteString("termination_by p => sizeOf p\ndecreasing_by " + by + "\n")
	none := "none"
	if tparams != "" {
		none = "(none : Option " + ty + ")"
	}
	fmt.Fprintf(&b, "\n@[simp, go_simp] theorem %s.chainLength_none%s : %s.chainLength %s = 0 := by\n  rw [%s.chainLength]\n", n, binders, n, none, n)
	fmt.Fprintf(&b, "\n@[simp, go_simp] theorem %s.chainLength_some%s (x' : %s) :\n    %s.chainLength (some x') = %s := by\n  rw [%s.chainLength]\n", n, binders, strings.Trim(ty, "()"), n, sum, n)
	return b.String()
}
