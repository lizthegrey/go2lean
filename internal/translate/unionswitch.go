package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// A type switch on the type parameter of a generic struct:
//
//	func (t *S[T]) M() {
//		switch t := any(t).(type) {
//		case *S[uint16]:
//			…
//
// for a constraint `type C interface{ uint16 | int32 }`. The method has one
// Lean definition for all the types (mono.go), so it gets one more instance,
// [C T], which says which type of the union T is. C is an inductive family with
// a constructor for each type, so a proof that does `cases` on it has T := UInt16
// in one goal and T := Int32 in the other, with no casts.
//
// In a case, t is the same pointer as the t outside. So lowerUnionSwitches makes
// the switch an if, with the variable outside in place of the one of the case,
// before any analysis: each rule about writes, aliases and panics sees one
// pointer. The model has a copy of the memory with the type of the case, and
// writes it back at the end of the case. So no code may leave the case before
// its end, other than by a panic. A case that does not use the variable of the
// switch needs no copy.

// unionCase is a case of such a switch.
type unionCase struct {
	v    *types.Var       // the pointer: a parameter or a local variable
	tp   *types.TypeParam // its type parameter
	con  *types.TypeName  // the constraint of tp
	term string           // the Go name of the type of the case
	bind bool             // the case uses the variable of the switch
}

// unionSwitches says what lowerUnionSwitches did.
type unionSwitches struct {
	cases map[*ast.IfStmt]*unionCase
	// why gives the reason for a switch that is still there.
	why map[*ast.TypeSwitchStmt]string
}

// unionConstraint gives the named constraint of a type parameter, if it is a
// union that a type switch can have: basic integer types with different Lean
// types. (int and int64 are both Int64, so Lean could not tell which one it is.)
func unionConstraint(tp *types.TypeParam) *types.TypeName {
	n, ok := types.Unalias(tp.Constraint()).(*types.Named)
	if !ok || !isIntegerUnion(tp) || n.TypeArgs().Len() > 0 {
		return nil
	}
	seen := map[string]bool{}
	for _, ty := range unionTerms(tp) {
		b, ok := types.Unalias(ty).(*types.Basic)
		if !ok {
			return nil
		}
		k := fmt.Sprint(intBits(b), isSigned(b))
		if seen[k] {
			return nil
		}
		seen[k] = true
	}
	return n.Obj()
}

// termName gives the name of a type of the union: byte is uint8.
func termName(ty types.Type) string {
	return types.Typ[types.Unalias(ty).(*types.Basic).Kind()].Name()
}

// lowerUnionSwitches rewrites the type switches that the model has.
func lowerUnionSwitches(pkg *types.Package, info *types.Info, files []*ast.File) *unionSwitches {
	u := &unionSwitches{cases: map[*ast.IfStmt]*unionCase{}, why: map[*ast.TypeSwitchStmt]string{}}
	for _, file := range files {
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body == nil {
				continue
			}
			obj, _ := info.Defs[fd.Name].(*types.Func)
			if obj == nil {
				continue
			}
			sig := obj.Type().(*types.Signature)
			if sig.RecvTypeParams().Len() == 0 && !hasUnionStruct(sig) {
				continue // not generic, or translated once for each type
			}
			list := func(l []ast.Stmt) {
				for i, s := range l {
					if sw, ok := s.(*ast.TypeSwitchStmt); ok {
						if out := u.lower(pkg, info, sw); out != nil {
							l[i] = out
						}
					}
				}
			}
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				switch n := n.(type) {
				case *ast.FuncLit:
					return false
				case *ast.BlockStmt:
					list(n.List)
				case *ast.CaseClause:
					list(n.Body)
				case *ast.CommClause:
					list(n.Body)
				}
				return true
			})
		}
	}
	return u
}

// lower gives the if for a type switch, or nil.
func (u *unionSwitches) lower(pkg *types.Package, info *types.Info, s *ast.TypeSwitchStmt) ast.Stmt {
	var x ast.Expr
	switch a := s.Assign.(type) {
	case *ast.AssignStmt:
		x = a.Rhs[0]
	case *ast.ExprStmt:
		x = a.X
	}
	conv, ok := ast.Unparen(ast.Unparen(x).(*ast.TypeAssertExpr).X).(*ast.CallExpr)
	if !ok || len(conv.Args) != 1 || !info.Types[conv.Fun].IsType() || !types.IsInterface(info.Types[conv.Fun].Type) {
		return nil
	}
	arg := info.Types[conv.Args[0]].Type
	if arg == nil || !mentionsTypeParam(arg, map[types.Type]bool{}) {
		return nil
	}
	no := func(why string) ast.Stmt {
		u.why[s] = why
		return nil
	}
	id, ok := ast.Unparen(conv.Args[0]).(*ast.Ident)
	if !ok {
		return no("on a value that is not a variable")
	}
	v, _ := info.Uses[id].(*types.Var)
	ptr, ok := types.Unalias(arg).(*types.Pointer)
	if v == nil || v.Parent() == pkg.Scope() || !ok {
		return no("on a variable that is not a pointer to a struct with one type parameter")
	}
	named, ok := types.Unalias(ptr.Elem()).(*types.Named)
	if !ok || named.TypeArgs().Len() != 1 || named.Obj().Pkg() != pkg {
		return no("on a variable that is not a pointer to a struct of the package with one type parameter")
	}
	if _, ok := named.Underlying().(*types.Struct); !ok {
		return no("on a variable that is not a pointer to a struct of the package with one type parameter")
	}
	tp, ok := types.Unalias(named.TypeArgs().At(0)).(*types.TypeParam)
	if !ok {
		return no("on a variable that is not a pointer to a struct of the package with one type parameter")
	}
	con := unionConstraint(tp)
	if con == nil || con.Pkg() != pkg {
		return no("whose type parameter has no constraint with a name in the package, that is a union of basic integer types of different sizes or signs")
	}
	if s.Init != nil {
		return no("with a statement before it")
	}

	type arm struct {
		cc *ast.CaseClause
		c  *unionCase
	}
	var arms []arm
	var def *ast.CaseClause
	for _, c := range s.Body.List {
		cc := c.(*ast.CaseClause)
		inner := info.Implicits[cc]
		bind := inner != nil && usesObject(info, cc.Body, inner)
		if why := leavesCase(cc.Body, bind); why != "" {
			return no(why)
		}
		if cc.List == nil {
			def = cc
		} else {
			if len(cc.List) != 1 {
				return no("with a case that has more than one type")
			}
			ty := info.Types[cc.List[0]].Type
			term := ""
			for _, t := range unionTerms(tp) {
				if inst, err := types.Instantiate(nil, named.Origin(), []types.Type{t}, false); err == nil && types.Identical(types.NewPointer(inst), ty) {
					term = termName(t)
				}
			}
			if term == "" {
				return no("with a case that is not the same pointer type for a type of the union")
			}
			arms = append(arms, arm{cc, &unionCase{v: v, tp: tp, con: con, term: term, bind: bind}})
		}
		if !bind {
			continue
		}
		if why := pointerUse(info, cc.Body, inner, v); why != "" {
			return no(why)
		}
		if cc.List == nil {
			return no("with a default case that uses the variable of the switch, which has the type any there")
		}
	}
	if len(arms) == 0 {
		return no("with no case for a type of the union")
	}

	var out ast.Stmt
	if def != nil {
		out = &ast.BlockStmt{Lbrace: def.Colon, List: def.Body, Rbrace: def.End()}
	}
	for i := len(arms) - 1; i >= 0; i-- {
		cc := arms[i].cc
		if inner := info.Implicits[cc]; inner != nil {
			ast.Inspect(cc, func(n ast.Node) bool {
				if id, ok := n.(*ast.Ident); ok && info.Uses[id] == inner {
					info.Uses[id] = v
				}
				return true
			})
			delete(info.Implicits, cc)
		}
		// A condition that no analysis knows the value of.
		zero := func() ast.Expr {
			lit := &ast.BasicLit{ValuePos: cc.Case, Kind: token.INT, Value: "0"}
			info.Types[lit] = types.TypeAndValue{Type: types.Typ[types.Int]}
			return lit
		}
		cond := &ast.BinaryExpr{X: zero(), OpPos: cc.Case, Op: token.EQL, Y: zero()}
		info.Types[cond] = types.TypeAndValue{Type: types.Typ[types.Bool]}
		st := &ast.IfStmt{If: cc.Case, Cond: cond, Body: &ast.BlockStmt{Lbrace: cc.Colon, List: cc.Body, Rbrace: cc.End()}, Else: out}
		u.cases[st] = arms[i].c
		out = st
	}
	return out
}

// leavesCase gives a reason if the code can leave the case before its end, or
// can run after it: then the model would not write the memory back. A loop is
// here too: its contracts name the variable of the case. If the case does not
// use the variable of the switch (bind), only a jump and a defer matter: a break
// leaves the switch, and the model has an if.
func leavesCase(list []ast.Stmt, bind bool) (why string) {
	for _, s := range list {
		ast.Inspect(s, func(n ast.Node) bool {
			switch n.(type) {
			case *ast.ReturnStmt:
				if !bind {
					break
				}
				why = "with a return in a case that uses its variable (set a variable, and return after the switch)"
			case *ast.BranchStmt, *ast.LabeledStmt:
				why = "with a break, a continue, a goto or a label in a case"
			case *ast.ForStmt, *ast.RangeStmt:
				if !bind {
					break
				}
				why = "with a loop in a case that uses its variable (put the loop in a function of its own)"
			case *ast.DeferStmt, *ast.GoStmt, *ast.FuncLit:
				why = "with a defer, a go statement or a function literal in a case"
			case *ast.TypeSwitchStmt:
				why = "with another type switch in a case"
			}
			return why == ""
		})
	}
	return why
}

// pointerUse gives a reason if the body of a case can make its variable inner a
// different pointer than v, or uses v by its own name, with its other type.
func pointerUse(info *types.Info, list []ast.Stmt, inner types.Object, v *types.Var) (why string) {
	is := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		return ok && inner != nil && info.Uses[id] == inner
	}
	for _, s := range list {
		ast.Inspect(s, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.Ident:
				if info.Uses[n] == types.Object(v) {
					why = "with a case that uses the variable outside the switch by its own name (give the variable of the switch the same name)"
				}
			case *ast.AssignStmt:
				if slices.ContainsFunc(n.Lhs, is) {
					why = "with a case that sets the variable of the switch to another pointer"
				}
			case *ast.UnaryExpr:
				if n.Op == token.AND && is(n.X) {
					why = "with a case that takes the address of the variable of the switch"
				}
			}
			return why == ""
		})
	}
	return why
}

func usesObject(info *types.Info, list []ast.Stmt, v types.Object) (found bool) {
	for _, s := range list {
		ast.Inspect(s, func(n ast.Node) bool {
			id, ok := n.(*ast.Ident)
			found = found || ok && info.Uses[id] == v
			return !found
		})
	}
	return found
}

// unionNeed is an instance [con T] of a function, for its type parameter tp.
type unionNeed struct {
	tp  *types.TypeParam
	con *types.TypeName
}

// unionNeedsOf gives the instances that a function needs: for its own type
// switches, and for the functions that it uses with a type parameter of its own.
func (t *translator) unionNeedsOf(fn *types.Func) []unionNeed {
	if t.unionNeeds == nil {
		t.findUnionNeeds()
	}
	return t.unionNeeds[fn.Origin()]
}

// ownUnionNeeds gives the instances that fn needs for its own type switches. The
// proof of its contract starts with a goal for each type of them.
func (t *translator) ownUnionNeeds(body *ast.BlockStmt) (own []unionNeed) {
	ast.Inspect(body, func(n ast.Node) bool {
		if s, ok := n.(*ast.IfStmt); ok && t.unions.cases[s] != nil {
			if n := (unionNeed{t.unions.cases[s].tp, t.unions.cases[s].con}); !slices.Contains(own, n) {
				own = append(own, n)
			}
		}
		return true
	})
	return own
}

func ownTypeParams(sig *types.Signature) *types.TypeParamList {
	if sig.RecvTypeParams().Len() > 0 {
		return sig.RecvTypeParams()
	}
	return sig.TypeParams()
}

func (t *translator) findUnionNeeds() {
	t.unionNeeds = map[*types.Func][]unionNeed{}
	if len(t.unions.cases) == 0 {
		return
	}
	add := func(fn *types.Func, n unionNeed) bool {
		if slices.Contains(t.unionNeeds[fn], n) {
			return false
		}
		t.unionNeeds[fn] = append(t.unionNeeds[fn], n)
		return true
	}
	// each calls do for each function of the package that has a model of its body.
	each := func(do func(fn *types.Func, body *ast.BlockStmt)) {
		for _, file := range t.files {
			for _, d := range file.Decls {
				fd, ok := d.(*ast.FuncDecl)
				if !ok || fd.Body == nil || docHas(fd.Doc, "//lean:trusted") || docHas(fd.Doc, "//lean:def") {
					continue
				}
				if fn, ok := t.info.Defs[fd.Name].(*types.Func); ok && ownTypeParams(fn.Type().(*types.Signature)).Len() > 0 {
					do(fn, fd.Body)
				}
			}
		}
	}
	each(func(fn *types.Func, body *ast.BlockStmt) {
		for _, n := range t.ownUnionNeeds(body) {
			add(fn, n)
		}
	})
	for changed := true; changed; {
		changed = false
		each(func(fn *types.Func, body *ast.BlockStmt) {
			ast.Inspect(body, func(n ast.Node) bool {
				id, ok := n.(*ast.Ident)
				if !ok {
					return true
				}
				used, ok := t.info.Uses[id].(*types.Func)
				if !ok {
					return true
				}
				sig := used.Type().(*types.Signature)
				args := t.info.Instances[id].TypeArgs
				if sig.Recv() != nil {
					if named := recvNamed(sig); named != nil {
						args = named.TypeArgs()
					}
				}
				params := ownTypeParams(used.Origin().Type().(*types.Signature))
				for _, need := range t.unionNeeds[used.Origin()] {
					for i := range params.Len() {
						if params.At(i) != need.tp || i >= args.Len() {
							continue
						}
						if tp, ok := types.Unalias(args.At(i)).(*types.TypeParam); ok {
							changed = add(fn, unionNeed{tp, need.con}) || changed
						}
					}
				}
				return true
			})
		})
	}
}

// unionClass tells if a function needs the class of the constraint con.
func (t *translator) unionClass(con *types.TypeName) bool {
	if t.unionNeeds == nil {
		t.findUnionNeeds()
	}
	for _, needs := range t.unionNeeds {
		if slices.ContainsFunc(needs, func(n unionNeed) bool { return n.con == con }) {
			return true
		}
	}
	return false
}

// unionClassDecl gives the class of a constraint, with two functions for each
// type: get is a value of a type F T for the case, or none if T is another
// type, and set puts it back.
func (t *translator) unionClassDecl(s *ast.TypeSpec) string {
	name := leanName(s.Name.Name)
	u := t.info.Defs[s.Name].Type().Underlying().(*types.Interface).EmbeddedType(0).(*types.Union)
	type term struct{ goName, leanTy string }
	var terms []term
	for i := range u.Len() {
		ty := u.Term(i).Type()
		terms = append(terms, term{termName(ty), t.leanType(ty, s)})
	}
	const insts = "[Inhabited T] → [DecidableEq T] → [GoInteger T] → "
	var b strings.Builder
	fmt.Fprintf(&b, "/-- `type %s interface`: which of its types `T` is, for a type switch. -/\n", s.Name.Name)
	fmt.Fprintf(&b, "class inductive %s : (T : Type) → %sType where\n", name, insts)
	var ctors []string
	for _, m := range terms {
		fmt.Fprintf(&b, "  | %s : %s %s\n", m.goName, name, m.leanTy)
		ctors = append(ctors, name+"."+m.goName)
	}
	fmt.Fprintf(&b, "attribute [instance] %s\n", strings.Join(ctors, " "))
	for _, m := range terms {
		arms := func(is, other string) {
			for _, o := range terms {
				r := other
				if o == m {
					r = is
				}
				fmt.Fprintf(&b, "  | _, _, _, _, .%s, %s\n", o.goName, r)
			}
		}
		fmt.Fprintf(&b, "\n/-- `x` with the type of the case `%s`, or `none` if `T` is another type. -/\n", m.goName)
		fmt.Fprintf(&b, "@[go_simp] def %s.%s.get (F : (T : Type) → %sType) :\n    {T : Type} → %s[%s T] → F T → Option (F %s)\n", name, m.goName, insts, insts, name, m.leanTy)
		arms("x => some x", "_ => none")
		fmt.Fprintf(&b, "\n/-- `x` after the case `%s`, which left `y`. -/\n", m.goName)
		fmt.Fprintf(&b, "@[go_simp] def %s.%s.set (F : (T : Type) → %sType) :\n    {T : Type} → %s[%s T] → F T → F %s → F T\n", name, m.goName, insts, insts, name, m.leanTy)
		arms("_, y => y", "x, _ => x")
	}
	return b.String()
}

// unionIf translates a case of a type switch on a type parameter.
func (f *funcCtx) unionIf(s *ast.IfStmt, c *unionCase, ind int) {
	outer := f.names[c.v]
	if outer == "" {
		// Another name for a place, such as t := &c.t (alias.go).
		f.t.unsupportedIn(s, "a type switch on a type parameter on a variable that is another name for a place (use a parameter)", 1136)
		return
	}
	con := leanName(c.con.Name()) + "." + c.term
	fam := fmt.Sprintf("(fun %s => %s)", leanName(c.tp.Obj().Name()), strip(f.t.leanType(c.v.Type(), s)))
	f.use(con + ".get")
	if !c.bind {
		f.line(ind, fmt.Sprintf("if let some _ := %s.get %s %s then", con, fam, outer))
		f.block(s.Body.List, ind+1)
		return
	}
	some := f.tmp("v")
	f.line(ind, fmt.Sprintf("if let some %s := %s.get %s %s then", some, con, fam, outer))
	inner := f.declare(c.v, c.v.Name(), 0)
	mut := f.mut[c.v]
	if mut {
		f.line(ind+1, fmt.Sprintf("let mut %s := %s", inner, some))
	} else {
		f.line(ind+1, fmt.Sprintf("let %s := %s", inner, some))
	}
	f.block(s.Body.List, ind+1)
	f.names[c.v] = outer
	if mut {
		f.use(con + ".set")
		f.line(ind+1, fmt.Sprintf("%s := %s.set %s %s %s", outer, con, fam, outer, inner))
	}
}

// use records a function of the class for the proof.
func (f *funcCtx) use(name string) {
	if !slices.Contains(f.switchDefs, name) {
		f.switchDefs = append(f.switchDefs, name)
	}
}
