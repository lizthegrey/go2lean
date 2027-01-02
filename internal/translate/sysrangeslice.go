package translate

import (
	"fmt"
	"go/ast"
	"go/types"
)

// sharedEntryRange handles range d.Parents[k] (Kit, #928). The model stores
// the map and its slices in one cell. Save the address and key, even if the
// loop changes d or k. The first read gives the original length. A later
// read at each value iteration sees element writes and can race with them.
func (sf *sysFunc) sharedEntryRange(s *ast.RangeStmt) (first string, read func() string) {
	ix, ok := ast.Unparen(s.X).(*ast.IndexExpr)
	if !ok {
		return "", nil
	}
	field, ok := ast.Unparen(ix.X).(*ast.SelectorExpr)
	if !ok {
		return "", nil
	}
	if _, ok := ast.Unparen(field.X).(*ast.Ident); !ok {
		return "", nil
	}
	info := sf.t.info
	m, ok := info.TypeOf(field).Underlying().(*types.Map)
	if !ok || !sysVal(m) {
		return "", nil
	}
	if _, ok := m.Elem().Underlying().(*types.Slice); !ok {
		return "", nil
	}
	if info.Types[ix.Index].Value == nil {
		switch k := ast.Unparen(ix.Index).(type) {
		case *ast.Ident:
		case *ast.SelectorExpr:
			// In d.Children[node.Name] the field read belongs to the
			// lookup, even if the loop later changes node.Name. Leave
			// promoted fields and receivers with effects out of this case.
			sel := info.Selections[k]
			if _, ok := ast.Unparen(k.X).(*ast.Ident); !ok || sel == nil || sel.Kind() != types.FieldVal || len(sel.Index()) != 1 {
				return "", nil
			}
		default:
			return "", nil
		}
	}
	addr, ok := sf.addr(field)
	if !ok || sf.replacesEntry(m) {
		return "", nil
	}
	cell, key := sf.tmp(), sf.tmp()
	sf.emit(s, fmt.Sprintf(".assign %d %s", cell, addr))
	sf.emit(s, fmt.Sprintf(".assign %d %s", key, sf.expr(ix.Index)))
	read = func() string {
		root := sf.load(s, fmt.Sprintf("(.var %d)", cell))
		return fmt.Sprintf("(.mapGet %s (.var %d) %s)", root, key, sf.zero(m.Elem()))
	}
	return read(), read
}

// Go keeps the original backing array after a replacement. The model has
// no address for that array. Refuse even a possible replacement through
// another pointer, in another function or goroutine, or at another key.
// A write to m[k][i] changes an element and keeps the array.
func (sf *sysFunc) replacesEntry(m *types.Map) bool {
	info := sf.t.info
	same := func(e ast.Expr) bool {
		return e != nil && info.TypeOf(e) != nil && types.Identical(info.TypeOf(e).Underlying(), m)
	}
	replaces := func(e ast.Expr) bool {
		if e == nil {
			return false
		}
		if ix, ok := ast.Unparen(e).(*ast.IndexExpr); ok && same(ix.X) {
			return true
		}
		_, field := ast.Unparen(e).(*ast.SelectorExpr)
		return field && same(e)
	}
	for fd := range sf.index {
		if fd.Body == nil {
			continue
		}
		for n := range ast.Preorder(fd.Body) {
			switch n := n.(type) {
			case *ast.AssignStmt:
				for _, l := range n.Lhs {
					if replaces(l) {
						return true
					}
				}
			case *ast.RangeStmt:
				if replaces(n.Key) || replaces(n.Value) {
					return true
				}
			case *ast.CallExpr:
				if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok {
					if b, ok := info.Uses[id].(*types.Builtin); ok && (b.Name() == "delete" || b.Name() == "clear") && same(n.Args[0]) {
						return true
					}
				}
			}
		}
	}
	return false
}
