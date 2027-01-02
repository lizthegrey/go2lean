package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
)

// rangeMap translates for k, v := range m for a map m. Go gives the entries in
// an order that is not fixed, so the model takes each order: rest has the
// entries that did not come yet, and each iteration takes any one of them, by
// sf.choice. An entry that the loop deleted before it came does not come.
//
// If the loop adds an entry, Go can give it or not, and an entry of rest has
// the value of the start. So the loop can change the map only by delete, or by
// m[k] = v for its own key k: see mapChange.
func (sf *sysFunc) rangeMap(s *ast.RangeStmt, index map[*ast.FuncDecl]int) {
	t := sf.t
	reject := func(msg string) {
		sf.errorf(s, msg)
		sf.insideRange(s)
	}
	if s.Tok == token.ASSIGN {
		reject("range with = (use :=)")
		return
	}
	rest, deletes := sf.tmp(), false
	x := ""
	if sf.owned(s.X) {
		sf.assignTo(rest, s.X, s)
	} else if addr, ok := sf.sharedMapKeys(s); ok {
		sf.emit(s, fmt.Sprintf(".assign %d %s", rest, sf.load(s, addr)))
	} else {
		obj, ok := sf.localRoot(s.X)
		if !ok {
			reject("range over a shared map (copy it to a variable with maps.Clone first)")
			return
		}
		var changed bool
		deletes, changed = sf.mapChange(s)
		if changed {
			reject("range over " + obj.Name() + ", which the loop changes (it can only delete entries, or only assign m[k] for the key k of the loop)")
			return
		}
		x = sf.expr(s.X)
		sf.emit(s, fmt.Sprintf(".assign %d %s", rest, x))
	}
	v := -1
	if id, ok := s.Value.(*ast.Ident); ok && id.Name != "_" {
		if sysHasRef(t.info.Types[s.X].Type.Underlying().(*types.Map).Elem()) {
			reject("a loop variable that is a copy of a slice or a map (use m[k])")
			return
		}
		v = sf.plain(sf.obj(id), s, "a loop variable")
	}
	k := -1
	if id, ok := s.Key.(*ast.Ident); ok && id.Name != "_" {
		k = sf.plain(sf.obj(id), s, "a loop variable")
	}
	i, entry := sf.tmp(), sf.tmp()
	top, pick, got, end := sf.newLabel(), sf.newLabel(), sf.newLabel(), sf.newLabel()
	sf.setLabel(top)
	sf.jz(s, fmt.Sprintf("(.len (.var %d))", rest), end)
	sf.emit(s, fmt.Sprintf(".assign %d (.lit 0)", i))
	sf.setLabel(pick)
	sf.jz(s, fmt.Sprintf("(.lt (.add (.var %d) (.lit 1)) (.len (.var %d)))", i, rest), got)
	sf.jz(s, sf.choice(s), got)
	sf.emit(s, fmt.Sprintf(".assign %d (.add (.var %d) (.lit 1))", i, i))
	sf.jmp(s, pick)
	sf.setLabel(got)
	// An entry is the list of its key and its value.
	sf.emit(s, fmt.Sprintf(".assign %d (.index (.var %d) (.var %d))", entry, rest, i))
	key := fmt.Sprintf("(.index (.var %d) (.lit 0))", entry)
	sf.emit(s, fmt.Sprintf(".assign %d (.mapDel (.var %d) %s)", rest, rest, key))
	if deletes {
		sf.jz(s, "(.mapHas "+x+" "+key+")", top)
	}
	if k >= 0 {
		sf.emit(s, fmt.Sprintf(".assign %d %s", k, key))
	}
	if v >= 0 && sysMapPtr(t.info.TypeOf(s.X)) {
		sf.unpack(v, sf.width(sf.obj(s.Value.(*ast.Ident)).Type()), fmt.Sprintf("(.index (.var %d) (.lit 1))", entry), s)
	} else if v >= 0 {
		sf.emit(s, fmt.Sprintf(".assign %d (.index (.var %d) (.lit 1))", v, entry))
	}
	// The same state for each order: the search has less to do.
	sf.emit(s, fmt.Sprintf(".assign %d (.lit 0)", entry))
	sf.emit(s, fmt.Sprintf(".assign %d (.lit 0)", i))
	sf.loops = append(sf.loops, loopLabels{brk: end, cont: top})
	sf.block(s.Body.List, index)
	sf.loops = sf.loops[:len(sf.loops)-1]
	sf.jmp(s, top)
	sf.setLabel(end)
	sf.emit(s, fmt.Sprintf(".assign %d .nil", rest)) // a break leaves entries
}

// sharedMapKeys handles for k := range g.Nodes (#1474). One tracked
// load gives all the keys, in any order, only if no entry can change.
// A write through a pointer in the map touches a different cell. The
// loop does not read the pointed-to struct.
func (sf *sysFunc) sharedMapKeys(s *ast.RangeStmt) (string, bool) {
	if s.Value != nil && !isBlank(s.Value) {
		return "", false
	}
	f, ok := ast.Unparen(s.X).(*ast.SelectorExpr)
	if !ok {
		return "", false
	}
	if _, ok := ast.Unparen(f.X).(*ast.Ident); !ok {
		return "", false
	}
	info := sf.t.info
	sel := info.Selections[f]
	if sel == nil || sel.Kind() != types.FieldVal || len(sel.Index()) != 1 {
		return "", false
	}
	m, ok := info.TypeOf(f).Underlying().(*types.Map)
	if !ok || !sysMapPtr(m) || !sysVal(m) || sf.replacesEntry(m) {
		return "", false
	}
	return sf.addr(f)
}

// mapChange says how the body of a range over a map changes the map, or a
// variable in the range expression. deletes: only by delete(m, x). changed: in
// a way that rangeMap has no model for.
func (sf *sysFunc) mapChange(s *ast.RangeStmt) (deletes, changed bool) {
	info := sf.t.info
	inX := map[types.Object]bool{}
	ast.Inspect(s.X, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && info.Uses[id] != nil {
			inX[info.Uses[id]] = true
		}
		return true
	})
	uses := func(e ast.Expr) types.Object {
		if id, ok := ast.Unparen(e).(*ast.Ident); ok {
			return info.Uses[id]
		}
		return nil
	}
	m := uses(s.X) // nil if the map is a part of a variable
	var k types.Object
	if id, ok := s.Key.(*ast.Ident); ok && !sf.t.sysAssigned[info.Defs[id]] {
		k = info.Defs[id]
	}
	sets := false
	target := func(l ast.Expr) {
		if l == nil {
			return
		}
		if at, ok := ast.Unparen(l).(*ast.IndexExpr); ok && m != nil && k != nil && uses(at.X) == m && uses(at.Index) == k {
			sets = true
			return
		}
		for {
			switch u := ast.Unparen(l).(type) {
			case *ast.IndexExpr:
				l = u.X
				continue
			case *ast.SelectorExpr:
				l = u.X
				continue
			case *ast.StarExpr:
				l = u.X
				continue
			case *ast.Ident:
				changed = changed || inX[info.Uses[u]]
			}
			return
		}
	}
	ast.Inspect(s.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			for _, l := range n.Lhs {
				target(l)
			}
		case *ast.IncDecStmt:
			target(n.X)
		case *ast.RangeStmt:
			target(n.Key)
			target(n.Value)
		case *ast.CallExpr:
			b, ok := uses(n.Fun).(*types.Builtin)
			if !ok {
				break
			}
			switch b.Name() {
			case "delete":
				if m != nil && uses(n.Args[0]) == m {
					deletes = true
				} else {
					target(n.Args[0])
				}
			case "clear", "copy":
				target(n.Args[0])
			}
		}
		return true
	})
	// An entry that the loop deletes and adds again can come a second time.
	return deletes, changed || deletes && sets
}

// sysRangesMap says that a function of the program has a range over a map.
func (t *translator) sysRangesMap(order []*ast.FuncDecl) bool {
	found := false
	for _, fd := range order {
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			if r, ok := n.(*ast.RangeStmt); ok {
				if ty := t.info.TypeOf(r.X); ty != nil {
					_, m := ty.Underlying().(*types.Map)
					found = found || m
				}
			}
			return !found
		})
	}
	return found
}
