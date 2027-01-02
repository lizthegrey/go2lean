package translate

// Definitions for contracts: //lean:def (issue #90, PLAN.md 8.66).
//
// A contract about the heap needs facts that the contract language cannot
// say well: that a list is a doubly linked list, that a cache keeps a node
// of its list for each key of its map. The programmer names such a fact
// with a Go function and gives its meaning in Lean:
//
//	// ok tells if l is a doubly linked list.
//	//
//	//lean:def h.heapNode.dlist Node.next Node.prev (Heap.at! h l).head none ∧
//	//lean:def   (Heap.at! h l).n.toInt = (List.nodes h l).length
//	func (l *List) ok() bool { … }
//
// The lines after //lean:def are the body of a Lean definition with the
// name of the function (List.ok), the heap h of the package (if it has
// marked types) and the parameters of the function. If the body names h0,
// the definition also takes the heap at the call, h0, and only a
// postcondition can call it: it says how the heap changed. A contract
// calls it as Go code calls the function, l.ok(), and reads the heap of the
// contract: the heap now, or the heap at the call in old(…). The translator
// does not translate the Go body, and the code cannot call the function:
// the Lean definition is what it means in a contract (docs/trust.md).
//
// The parameters have the types of the model (an int is an Int64), and an
// argument is a variable, a field of one, a constant, nil, old(…) of one,
// or a call of a definition with a result that is not a bool or an
// integer. A []*T of a marked type T is a list of addresses,
// _root_.List (Ref T), as Store.reach gives: its argument is a call of a
// definition. The result is a Prop for a bool, an Int for an integer (the
// integers of contracts), the list of addresses for a []*T, and for
// another type, the type of the Lean body (Lean infers it).

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/types"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
)

// leanDef is a function with //lean:def.
type leanDef struct {
	fd   *ast.FuncDecl
	obj  *types.Func
	text []string // the lines of the Lean body
}

// defDirective gives the lines of the Lean body of a //lean:def function,
// or nil if fd has none. The text of each line is kept with its spaces
// after the first, so that the Lean body keeps its layout.
func (t *translator) defDirective(fd *ast.FuncDecl) []string {
	if fd.Doc == nil {
		return nil
	}
	var lines []string
	found := false
	for _, c := range fd.Doc.List {
		rest, ok := strings.CutPrefix(c.Text, "//lean:def")
		if !ok || (rest != "" && rest[0] != ' ') {
			continue
		}
		found = true
		rest = strings.TrimPrefix(rest, " ")
		if strings.TrimSpace(rest) != "" {
			lines = append(lines, strings.TrimRight(rest, " \t"))
		}
	}
	if !found {
		return nil
	}
	if len(lines) == 0 {
		lines = []string{""}
	}
	return lines
}

// collectDef records fd if it has //lean:def, and tells if it has. The
// other directives of a definition are errors.
func (t *translator) collectDef(fd *ast.FuncDecl) bool {
	lines := t.defDirective(fd)
	if lines == nil {
		return false
	}
	obj, ok := t.info.Defs[fd.Name].(*types.Func)
	if !ok {
		return false
	}
	if t.leanDefs == nil {
		t.leanDefs = map[*types.Func]*leanDef{}
	}
	d := &leanDef{fd: fd, obj: obj, text: lines}
	t.leanDefs[obj] = d
	for _, dir := range t.directives(fd.Doc) {
		if dir.kind != "def" {
			t.errorf(dir.pos, "//lean:%s is not permitted on a //lean:def function: it is a definition for contracts, and go2lean does not translate its body", dir.kind)
		}
	}
	sig := obj.Type().(*types.Signature)
	switch {
	case strings.TrimSpace(strings.Join(lines, "")) == "":
		t.errorf(fd.Pos(), "//lean:def needs the Lean body of the definition after it, such as //lean:def (Heap.at! h p).n > 0")
	case sig.Results().Len() != 1:
		t.errorf(fd.Pos(), "a //lean:def function needs one result: it is a value in a contract")
	case sig.Variadic():
		t.unsupportedIn(fd, "//lean:def on a function with a ... parameter", heapIssue)
	}
	if t.hasHeapTypes() {
		for _, p := range allParams(sig) {
			if p.Name() == "h" || p.Name() == "h0" {
				t.errorf(p.Pos(), "a parameter of a //lean:def function cannot be named %s: h is the heap in its Lean body, and h0 the heap at the call", p.Name())
			}
		}
	}
	return true
}

// hasHeapTypes tells if the package has types marked //lean:heap.
func (t *translator) hasHeapTypes() bool {
	found := false
	for _, f := range t.files {
		for _, d := range f.Decls {
			g, ok := d.(*ast.GenDecl)
			if !ok {
				continue
			}
			for _, s := range g.Specs {
				if ts, ok := s.(*ast.TypeSpec); ok {
					if obj, ok := t.info.Defs[ts.Name].(*types.TypeName); ok && heapNamed(obj.Type()) != nil {
						found = true
					}
				}
			}
		}
	}
	return found
}

// defType gives the Lean type of the result of a //lean:def function ("":
// Lean infers it from the body), and its kind in a contract.
func (t *translator) defType(ty types.Type) (string, specKind) {
	switch {
	case isBool(ty):
		return "Prop", kProp
	case isInteger(ty):
		return "Int", kInt
	}
	if l := t.defList(ty); l != "" {
		return l, kList
	}
	return "", kOther
}

// defList gives _root_.List (Ref T) for a []*T of a marked type T, or "".
func (t *translator) defList(ty types.Type) string {
	if s, ok := types.Unalias(ty).(*types.Slice); ok {
		if tn := heapPtrElem(s.Elem()); tn != nil {
			return "_root_.List (" + t.heapRef(tn, nil) + ")"
		}
	}
	return ""
}

// defParamType gives the Lean type of a parameter of a //lean:def
// function: the type of the model, or the list of addresses for a []*T.
func (t *translator) defParamType(ty types.Type, at ast.Node) string {
	if l := t.defList(ty); l != "" {
		return l
	}
	return t.leanType(ty, at)
}

// usesOld tells if the Lean body of a definition names h0, the heap at the
// call.
func (d *leanDef) usesOld() bool { return d.names("h0") }

// usesHeap tells if the Lean body of a definition names h, the heap.
func (d *leanDef) usesHeap() bool { return d.names("h") || d.usesOld() }

// names tells if the Lean body names the variable w: w as a word, not
// after a dot (x.h is a field).
func (d *leanDef) names(w string) bool {
	for _, l := range d.text {
		for i := 0; i+len(w) <= len(l); i++ {
			if l[i:i+len(w)] == w && (i == 0 || (!isLeanIdentByte(l[i-1]) && l[i-1] != '.')) &&
				(i+len(w) == len(l) || !isLeanIdentByte(l[i+len(w)])) {
				return true
			}
		}
	}
	return false
}

func isLeanIdentByte(c byte) bool { return isIdentByte(c) || c == '\'' || c == '!' || c == '?' }

// leanDefsText gives the Lean definitions of the //lean:def functions, in
// the order of the source, after the structures and the heap.
func (t *translator) leanDefsText() string {
	var defs []*leanDef
	for _, d := range t.leanDefs {
		defs = append(defs, d)
	}
	sortDefs(t, defs)
	var b strings.Builder
	for _, d := range defs {
		sig := d.obj.Type().(*types.Signature)
		if sig.Results().Len() != 1 || sig.Variadic() {
			continue
		}
		pos := t.fset.Position(d.fd.Pos())
		recv := ""
		if sig.Recv() != nil {
			recv = fmt.Sprintf("(%s %s) ", sig.Recv().Name(), types.TypeString(sig.Recv().Type(), t.qualifier))
		}
		fmt.Fprintf(&b, "\n/-- `func %s%s%s` (%s:%d), a definition for contracts (`//lean:def`). -/\n", recv, d.fd.Name.Name,
			strings.TrimPrefix(types.TypeString(sig, t.qualifier), "func"), filepath.Base(pos.Filename), pos.Line)
		head, rt := t.leanDefSig(d)
		fmt.Fprintf(&b, "def %s", head)
		if rt != "" {
			fmt.Fprintf(&b, " : %s", rt)
		}
		b.WriteString(" :=\n")
		for _, l := range d.text {
			b.WriteString("  " + l + "\n")
		}
	}
	return b.String()
}

// leanDefSig gives the name and the parameters of the Lean definition d, and
// the type of its result ("": Lean infers it from the body).
func (t *translator) leanDefSig(d *leanDef) (head, result string) {
	sig := d.obj.Type().(*types.Signature)
	t.ns = recvNamed(sig)
	defer func() { t.ns = nil }()
	var b strings.Builder
	b.WriteString(t.funcLeanName(d.obj))
	tbinders, _ := t.typeBinders(sig, d.fd)
	for _, tb := range tbinders {
		b.WriteString(" " + tb)
	}
	if t.hasState() && d.usesHeap() {
		fmt.Fprintf(&b, " (h : %s)", t.memIn(d.obj))
		if d.usesOld() {
			fmt.Fprintf(&b, " (h0 : %s)", t.memIn(d.obj))
		}
	}
	for i, p := range allParams(sig) {
		n := p.Name()
		if n == "" || n == "_" {
			n = fmt.Sprintf("arg%d", i)
		}
		fmt.Fprintf(&b, " (%s : %s)", leanName(n), t.defParamType(p.Type(), d.fd))
	}
	result, _ = t.defType(sig.Results().At(0).Type())
	return b.String(), result
}

// sortDefs puts the definitions in the order of the source.
func sortDefs(t *translator, defs []*leanDef) {
	less := func(a, b *leanDef) bool {
		pa, pb := t.fset.Position(a.fd.Pos()), t.fset.Position(b.fd.Pos())
		if pa.Filename != pb.Filename {
			return pa.Filename < pb.Filename
		}
		return pa.Offset < pb.Offset
	}
	for i := 1; i < len(defs); i++ {
		for j := i; j > 0 && less(defs[j], defs[j-1]); j-- {
			defs[j], defs[j-1] = defs[j-1], defs[j]
		}
	}
}

// checkDefUses rejects a use of a //lean:def function in code: it is a
// definition for contracts, and its Go body is not translated.
func (t *translator) checkDefUses(body ast.Node) {
	if len(t.leanDefs) == 0 || body == nil {
		return
	}
	ast.Inspect(body, func(n ast.Node) bool {
		var id *ast.Ident
		switch n := n.(type) {
		case *ast.Ident:
			id = n
		case *ast.SelectorExpr:
			id = n.Sel
		default:
			return true
		}
		if fn, ok := t.info.Uses[id].(*types.Func); ok && t.leanDefs[fn.Origin()] != nil {
			t.errorf(id.Pos(), "%s is a //lean:def function, a definition for contracts: the code cannot use it (go2lean does not translate its body)", fn.Name())
		}
		return true
	})
}

// defCall translates a call of a //lean:def function in a contract: the
// Lean definition, applied to the heap of the contract and the arguments.
func (c *specCtx) defCall(e *ast.CallExpr, d *leanDef) specVal {
	t := c.f.t
	sig := d.obj.Type().(*types.Signature)
	if sig.Results().Len() != 1 {
		return c.errorf("%s needs one result", d.obj.Name())
	}
	args := e.Args
	if sig.Recv() != nil {
		sel, ok := ast.Unparen(e.Fun).(*ast.SelectorExpr)
		if !ok {
			return c.errorf("a method of //lean:def needs a receiver")
		}
		args = append([]ast.Expr{sel.X}, args...)
	}
	if c.f.fd != nil && docHas(c.f.fd.Doc, "//lean:trusted") {
		// The contract is an axiom for each GoAny, and some of them are the form of no Go
		// value (GoAny.named with too few fields): a definition can see that, so a
		// contract that is true in Go could be a false axiom. A type parameter of the
		// definition can be an any in this call, and one of the trusted function in the
		// axiom, which is for each type.
		what := ""
		if t.givesAny(sig.Params()) {
			what = "takes an any"
		}
		for _, a := range args {
			switch ty := c.info.Types[a].Type; {
			case what != "" || ty == nil:
			case t.givesAny(ty):
				what = "takes an any in this call"
			case hasTypeParam(ty, map[types.Type]bool{}):
				what = "takes a value of a type parameter (it can be an any)"
			}
		}
		if what != "" {
			return c.errorf("%s %s, and the contract of a //lean:trusted function cannot call such a definition: it is assumed for each value of the Lean type of any, also for those that no Go value has (issue #1618). Give the function a parameter of the type itself", d.obj.Name(), what)
		}
	}
	call := t.funcLeanName(d.obj)
	if !slices.Contains(c.f.defs, call) {
		c.f.defs = append(c.f.defs, call)
	}
	if t.hasState() && d.usesHeap() {
		if fn := t.funcObj(c.f.fd); t.inMemOf(fn) != t.inMemOf(d.obj) {
			return c.errorf("%s and %s have different heaps: the nodes of a generic //lean:heap type are in the heap of the functions with its type parameters", d.obj.Name(), fn.Name())
		}
		h, ok := c.heap()
		if !ok {
			return specVal{kind: kOther}
		}
		call += " " + h
		if d.usesOld() {
			// The heap at the call too: only in a postcondition, or in the invariant of a loop.
			if !c.ensures && c.d.kind != "invariant" || c.old {
				return c.errorf("%s names h0, the heap at the call: only a //lean:ensures or a //lean:invariant can call it, not in old(…)", d.obj.Name())
			}
			saved := c.old
			c.old = true
			h0, ok := c.heap()
			c.old = saved
			if !ok {
				return specVal{kind: kOther}
			}
			call += " " + h0
		}
	}
	ps := allParams(sig)
	if len(args) != len(ps) {
		return c.errorf("%s needs %d arguments", d.obj.Name(), len(ps))
	}
	// The types of the parameters in this call: a T of a generic function can be an any.
	in := make([]types.Type, len(ps))
	for i, p := range ps {
		in[i] = p.Type()
	}
	if inst, ok := c.info.Types[ast.Unparen(e.Fun)].Type.(*types.Signature); ok {
		n := len(ps) - inst.Params().Len() // the receiver
		for i := range inst.Params().Len() {
			in[n+i] = inst.Params().At(i).Type()
		}
	}
	for i, a := range args {
		if isNil(c.info, a) && t.defList(in[i]) != "" {
			call += " []" // a nil slice of addresses: the empty list
			continue
		}
		if isNil(c.info, a) {
			if it := t.ifaceOf(in[i]); it != nil {
				call += " " + leanName(it.Name()) + ".nil"
				continue
			}
			if isAny(in[i]) {
				t.usesAny = true
				call += " " + t.anyNil()
				continue
			}
			if isMap(in[i]) || isSliceType(in[i]) {
				return c.errorf("the argument %d of %s is nil, and the parameter has the type %s: a contract has no nil for it. Give the function a variable, or say x == nil in the contract", i+1, d.obj.Name(), types.TypeString(in[i], t.qualifier))
			}
		}
		v, ok := c.defArg(a)
		if !ok {
			return specVal{kind: kOther}
		}
		if why := t.defArgConverts(c.info.Types[a].Type, in[i]); why != "" {
			return c.errorf("the argument %d of %s %s", i+1, d.obj.Name(), why)
		}
		if t.defList(in[i]) != "" && v.kind != kList {
			return c.errorf("the argument %d of %s is a list of addresses: give a call of a //lean:def function that gives one", i+1, d.obj.Name())
		}
		if v.kind == kInt {
			// The variable of a quantifier is a mathematical integer (see
			// funcApp and mapKey for the same conversion).
			it := in[i]
			if isAny(it) {
				it = c.info.Types[a].Type
			}
			v.s = "(" + t.leanType(it.Underlying(), a) + ".ofInt " + atom(v.s) + ")"
		}
		if from := c.info.Types[a].Type; isAny(in[i]) && !isAny(from) {
			// Go converts the argument to any.
			if !c.f.anyKeepsNoMemory(a, from) {
				return specVal{kind: kOther}
			}
			t.usesAny = true
			to := "GoAny.ofError"
			if ctor, ok := t.anyCtor(from); ok {
				to = anyTo(ctor)
			}
			v.s = "(" + to + " " + atom(v.s) + ")"
		}
		call += " " + atom(v.s)
	}
	rt, k := t.defType(sig.Results().At(0).Type())
	_ = rt
	return specVal{s: "(" + call + ")", kind: k}
}

// defArgConverts tells why a contract cannot give a value of type from to a parameter of
// type to of a //lean:def function, where Go converts it to an interface, or "". The
// contract language has the conversions to any of an error and of the types of anyCtor.
func (t *translator) defArgConverts(from, to types.Type) string {
	if from == nil || from == types.Typ[types.UntypedNil] || !types.IsInterface(to) || isTypeParam(to) || types.Identical(from, to) {
		return ""
	}
	shown := "is a value of type " + types.TypeString(from, t.qualifier) + ", and the parameter has the type " + typeString(to, t.qualifier)
	if isAny(to) {
		if _, ok := t.anyCtor(from); ok || isAny(from) || isError(from) {
			return ""
		}
		return shown + ": a contract can put an integer, a string, a bool, an error, or a struct or a named type that has a form in an any (docs/subset.md) in it. Give the function a parameter of the type itself"
	}
	return shown + ": a contract does not convert to that interface. Give the function a parameter of the type itself"
}

// defArg translates an argument of a //lean:def function: the value of the
// model (an Int64, a Bool), not the value of the contract language (an
// Int, a Prop). So it is a variable, a field of one, a constant, nil,
// old(…) of one, or a call of a definition whose result is not a bool or
// an integer.
func (c *specCtx) defArg(a ast.Expr) (specVal, bool) {
	for {
		// old(…) of a constant is the constant.
		call, ok := ast.Unparen(a).(*ast.CallExpr)
		if !ok || len(call.Args) != 1 {
			break
		}
		if id, ok := ast.Unparen(call.Fun).(*ast.Ident); !ok || id.Name != "lean_old" || !c.isConst(call.Args[0]) {
			break
		}
		a = call.Args[0]
	}
	tv := c.info.Types[a]
	if tv.Value != nil {
		ty := c.f.t.leanType(tv.Type, a)
		switch tv.Value.Kind() {
		case constant.Bool:
			return specVal{s: strconv.FormatBool(constant.BoolVal(tv.Value)), kind: kOther}, true
		case constant.Int:
			return specVal{s: "(" + tv.Value.ExactString() + " : " + ty + ")", kind: kOther}, true
		case constant.String:
			return specVal{s: stringLit(constant.StringVal(tv.Value)), kind: kOther}, true
		}
	}
	ok := true
	ast.Inspect(a, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.Ident, *ast.SelectorExpr, *ast.StarExpr, *ast.ParenExpr, *ast.BasicLit:
		case *ast.IndexExpr:
			return false // the index is a value of the contract language
		case *ast.CallExpr:
			if id, isID := ast.Unparen(n.Fun).(*ast.Ident); isID && id.Name == "lean_old" {
				return true
			}
			if d := c.defFunc(n); d != nil {
				if _, k := c.f.t.defType(d.obj.Type().(*types.Signature).Results().At(0).Type()); k == kProp || k == kInt {
					ok = false
				}
				return false
			}
			ok = false
		default:
			if _, isExpr := n.(ast.Expr); isExpr {
				ok = false
			}
		}
		return ok
	})
	if !ok {
		c.errorf("an argument of a //lean:def function is a variable, a field of one, a constant, nil, old(…) of one, or a call of a //lean:def function whose result is not a bool or an integer")
		return specVal{}, false
	}
	saved := c.raw
	c.raw = true
	v := c.expr(a)
	c.raw = saved
	return v, true
}

// isConst tells if e is a constant, or old(…) of one.
func (c *specCtx) isConst(e ast.Expr) bool {
	if call, ok := ast.Unparen(e).(*ast.CallExpr); ok && len(call.Args) == 1 {
		if id, ok := ast.Unparen(call.Fun).(*ast.Ident); ok && id.Name == "lean_old" {
			return c.isConst(call.Args[0])
		}
	}
	return c.info.Types[e].Value != nil
}

// defFunc gives the //lean:def function that e calls, or nil.
func (c *specCtx) defFunc(e *ast.CallExpr) *leanDef {
	if len(c.f.t.leanDefs) == 0 {
		return nil
	}
	var id *ast.Ident
	switch fn := ast.Unparen(e.Fun).(type) {
	case *ast.Ident:
		id = fn
	case *ast.SelectorExpr:
		id = fn.Sel
	default:
		return nil
	}
	fn, ok := c.info.Uses[id].(*types.Func)
	if !ok {
		if sel, ok2 := ast.Unparen(e.Fun).(*ast.SelectorExpr); ok2 {
			if s := c.info.Selections[sel]; s != nil {
				fn, ok = s.Obj().(*types.Func)
			}
		}
	}
	if !ok || fn == nil {
		return nil
	}
	return c.f.t.leanDefs[fn.Origin()]
}

// givesAny is holdsAny, also for an interface of the package: its sum type has a case
// for a struct with an any in it.
func (t *translator) givesAny(ty types.Type) bool {
	return holdsAnyIn(ty, func() bool {
		return slices.ContainsFunc(t.methodTypes(), func(m methodType) bool { return holdsAny(m.ty) })
	}, map[types.Type]bool{})
}
