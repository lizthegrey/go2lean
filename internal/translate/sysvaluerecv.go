package translate

import (
	"fmt"
	"go/ast"
	"go/types"
	"strings"
)

// A method with a value receiver in a concurrent program (issue #928).
//
// Go copies the receiver before the call, so `p.Get()` reads each field of p, and
// each of these reads can be in a race. The method then has a variable of its own.
//
// The model does the same: the copy is one load for each field that is shared
// memory. If the receiver is one value in the method (sysVal), the loads make that
// value. If it is flat there (it has a field that the model does not have, or the
// method takes its address), the copy has new cells.
//
// The elements of a slice or a map are not copied: the method reads those of the
// caller. So for a receiver with one of these, the rules are those of an argument: it
// is in a variable of the caller that is not shared, and the method does not change it
// (sysParamObj).

// valueRecv gives the receiver of a function that is a method with a value receiver,
// or nil.
func (t *translator) valueRecv(fd *ast.FuncDecl) *types.Var {
	if fd == nil || fd.Recv == nil {
		return nil
	}
	recv := t.info.Defs[fd.Name].Type().(*types.Signature).Recv()
	if recv == nil {
		return nil
	}
	if _, ptr := types.Unalias(recv.Type()).(*types.Pointer); ptr {
		return nil
	}
	return recv
}

// copiedArgs gives the values that Go copies for the call c: a value receiver, and the
// arguments. A rule about the arguments of a call is about the receiver too.
func (t *translator) copiedArgs(c *ast.CallExpr) []ast.Expr {
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok || t.info.Selections[sel] == nil || t.valueRecv(t.sysTarget(c, t.sysByObj)) == nil {
		return c.Args
	}
	return append([]ast.Expr{sel.X}, c.Args...)
}

// sysSyncInside gives a field of ty, at any depth, that is a lock, a WaitGroup or an
// atomic value, or "": a copy of one is another one.
func (sf *sysFunc) sysSyncInside(ty types.Type) string {
	st := sysStruct(ty)
	if st == nil {
		return ""
	}
	for i := 0; i < st.NumFields(); i++ {
		f := st.Field(i)
		switch kind := sf.fieldKind(f.Type()); {
		case kind == "handle", sysAtomic(f.Type()):
			return f.Name()
		case kind == "struct":
			if name := sf.sysSyncInside(f.Type()); name != "" {
				return f.Name() + "." + name
			}
		}
	}
	return ""
}

// recvRef tells if the value x of a receiver has elements that another variable can
// have, other than one of the caller that is not shared.
func (sf *sysFunc) recvRef(x ast.Expr) bool {
	if ty := sf.t.info.TypeOf(x); ty == nil || !sysHasRef(ty) || sf.owned(x) {
		return false
	}
	_, ok := sf.localRoot(x)
	return !ok
}

// recvArgs gives the arguments of the call c for the receiver of fd, a method with a
// value receiver recv.
func (sf *sysFunc) recvArgs(c *ast.CallExpr, recv *types.Var) []string {
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	s := sf.t.info.Selections[sel]
	if !ok || s == nil || s.Kind() != types.MethodVal {
		sf.errorf(c.Fun, "a method expression (call the method of a value)")
		return nil
	}
	if len(s.Index()) != 1 {
		sf.errorf(c.Fun, "a method with a value receiver of an embedded field")
		return nil
	}
	ty, flat := recv.Type(), sf.flat(recv)
	if name := sf.sysSyncInside(ty); name != "" {
		sf.errorf(c.Fun, "a method with a value receiver that has the lock or the atomic value "+name+" in it (Go copies it: use a pointer receiver)")
		return nil
	}
	_, ptr := types.Unalias(sf.t.info.TypeOf(sel.X)).(*types.Pointer)
	from, _, shared := sf.tupleOf(sel.X)
	switch {
	case sysHasRef(ty) && (flat || shared || ptr || sf.recvRef(sel.X)):
		sf.errorf(sel.X, "a shared slice or map, or a struct with one, as a value receiver (copy it to a variable with slices.Clone or maps.Clone first)")
		return nil
	case !shared && ptr:
		sf.errorf(sel.X, "this pointer for a method with a value receiver (use a pointer variable or a value)")
		return nil
	}
	// get gives the value of a leaf of the receiver, of its slot and its path.
	var get func(slot int, path []int) string
	if shared {
		// A load through a nil pointer panics, as the copy of *p does in Go: a
		// pointer that can be nil has a cell (mapPointers).
		sf.nilCheck(sel.X)
		get = func(slot int, _ []int) string {
			return sf.load(sel.X, fmt.Sprintf("(.var %d)", from+slot))
		}
	} else {
		v := sf.expr(sel.X)
		if !flat {
			return []string{v}
		}
		tmp := sf.tmp()
		sf.emit(sel.X, fmt.Sprintf(".assign %d %s", tmp, v))
		get = func(_ int, path []int) string {
			out := fmt.Sprintf("(.var %d)", tmp)
			for _, k := range path {
				out = fmt.Sprintf("(.index %s (.lit %d))", out, k)
			}
			return out
		}
	}
	// walk gives the value of the struct, and the values of its leaves, "" for a field
	// that the model does not have.
	var leaves []string
	var walk func(st *types.Struct, path []int) string
	walk = func(st *types.Struct, path []int) string {
		out := ".nil"
		for i := 0; i < st.NumFields(); i++ {
			ft, at := st.Field(i).Type(), append(path[:len(path):len(path)], i)
			v := ""
			switch sf.fieldKind(ft) {
			case "struct":
				v = walk(sysStruct(ft), at)
			case "cell":
				v = get(len(leaves), at)
				leaves = append(leaves, v)
			default:
				leaves = append(leaves, "")
			}
			out = "(.snoc " + out + " " + v + ")"
		}
		return out
	}
	packed := walk(sysStruct(ty), nil)
	if !flat {
		return []string{packed}
	}
	first := sf.tmp()
	var inits, out []string
	for _, v := range leaves {
		if v == "" {
			out = append(out, "(.lit 0)")
			continue
		}
		out = append(out, fmt.Sprintf("(.add (.var %d) (.lit %d))", first, len(inits)))
		inits = append(inits, v)
	}
	if len(inits) > 0 {
		sf.emit(sel.X, fmt.Sprintf(".alloc %d [%s]", first, strings.Join(inits, ", ")))
	}
	return out
}
