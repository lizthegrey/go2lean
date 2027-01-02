// Package kidslicereject has writes to memory with two names, in structs that contain themselves
// through a slice (issue #1566).
package kidslicereject

type N struct {
	kids []*N
	k    int
}

type V struct {
	name string
	sub  []V
}

func mk(a int) *N { return &N{k: a, kids: []*N{&N{k: a + 1}, &N{k: a + 2}}} }

func mv() V { return V{name: "r", sub: []V{{name: "s"}, {"t", []V{{name: "u"}}}}} }

//lean:may_panic
func AppendThenWrite(a int) int {
	n := mk(a)
	c := &N{k: 1}
	n.kids = append(n.kids, c)
	c.k = 9
	return n.kids[2].k
}

//lean:may_panic
func CopyStruct(a int) int { n := mk(a); x := *n; x.kids[0].k = 9; return n.kids[0].k }

//lean:may_panic
func CopyVal(a int) string { v := mv(); w := v; w.sub[0].name = "z"; return v.sub[0].name }

//lean:may_panic
func CopyVal2(a int) string {
	v := mv()
	w := v.sub[1]
	w.sub[0].name = "z"
	return v.sub[1].sub[0].name
}

//lean:may_panic
func SameTwice(a int) int {
	n := mk(a)
	c := &N{k: 1}
	n.kids[0], n.kids[1] = c, c
	n.kids[0].k = 7
	return n.kids[1].k
}

//lean:may_panic
func SameElem(a int) int { n := mk(a); n.kids[0] = n.kids[1]; n.kids[0].k = 7; return n.kids[1].k }

//lean:may_panic
func AliasSlice(a int) int { n := mk(a); m := n.kids; m[0] = &N{k: 50}; return n.kids[0].k }

//lean:may_panic
func MoveKids(a int) int { n, m := mk(a), mk(3); n.kids = m.kids; n.kids[0].k = 77; return m.kids[0].k }

//lean:may_panic
func Cycle(a int) int { n := mk(a); n.kids[0] = n; n.k = 4; return n.kids[0].k }

//lean:may_panic
func SelfVal(a int) string {
	v := mv()
	v.sub[0] = v
	v.sub[0].name = "q"
	return v.name + v.sub[0].name
}

//lean:may_panic
func SelfVal2(a int) int {
	v := mv()
	v.sub = append(v.sub, v)
	v.sub[0].name = "q"
	return len(v.sub[2].sub[0].name)
}

//lean:may_panic
func HelperVal(a int) string { v := mv(); chg(v); return v.sub[0].name }

//lean:may_panic
func chg(v V) { v.sub[0].name = "W" }

//lean:may_panic
func RetAlias(a int) int { n := mk(a); c := first(n); c.k = 30; return n.kids[0].k }

//lean:may_panic
func first(n *N) *N { return n.kids[0] }

//lean:may_panic
func MapOf(a int) int {
	m := map[string]V{"a": mv()}
	v := m["a"]
	v.sub[0].name = "long"
	return len(m["a"].sub[0].name)
}

// A node that reaches itself through the slice (issue #1877).

//lean:may_panic
func CycleAppend() bool {
	a := &N{k: 1}
	b := &N{kids: []*N{a}}
	a.kids = append(a.kids, b)
	return len(a.kids[0].kids[0].kids) == 0
}

//lean:may_panic
func CycleElement() bool {
	a := &N{k: 1, kids: []*N{nil}}
	b := &N{kids: []*N{a}}
	a.kids[0] = b
	return a.kids[0].kids[0].kids[0] == nil
}

//lean:may_panic
func CycleSlice() bool {
	a := &N{k: 1}
	b := &N{kids: []*N{a}}
	a.kids = b.kids
	return len(a.kids[0].kids) == 0
}

//lean:may_panic
func CycleLiteral() bool {
	a := &N{k: 1}
	b := &N{kids: []*N{a}}
	a.kids = []*N{b}
	return len(a.kids[0].kids[0].kids) == 0
}

//lean:may_panic
func CycleValue() bool {
	s := []V{{name: "a"}}
	w := V{sub: s}
	s[0] = w
	return len(s[0].sub[0].sub) == 0
}

//lean:may_panic
func CycleCopy() bool {
	a := &N{kids: []*N{nil}}
	w := []*N{&N{kids: []*N{a}}}
	copy(a.kids, w)
	return a.kids[0].kids[0].kids[0] == nil
}

//lean:may_panic
func CycleSpread() bool {
	a := &N{}
	w := []*N{&N{kids: []*N{a}}}
	a.kids = append(a.kids, w...)
	return len(a.kids[0].kids[0].kids) == 0
}

//lean:may_panic
func CycleSwap() bool {
	a := &N{kids: []*N{nil}}
	b := &N{kids: []*N{a}}
	a.kids[0], b.kids[0] = b.kids[0], a.kids[0]
	return a.kids[0] == nil || a.kids[0].kids[0] == nil
}

// copy makes a node its own child.

//lean:may_panic
func CopyNode() bool {
	a := &N{k: 1, kids: []*N{&N{k: 2, kids: []*N{&N{k: 3}}}}}
	copy(a.kids[0].kids, a.kids)
	return a.kids[0].kids[0].kids[0].k == 3
}

//lean:may_panic
func CopyCount() bool {
	a := &N{k: 1, kids: []*N{&N{k: 2, kids: []*N{&N{k: 3}}}}}
	n := copy(a.kids[0].kids, a.kids)
	_ = n
	return a.kids[0].kids[0].kids[0].k == 3
}

//lean:may_panic
func CopyIf() bool {
	a := &N{k: 1, kids: []*N{&N{k: 2, kids: []*N{&N{k: 3}}}}}
	if copy(a.kids[0].kids, a.kids) > 5 {
		return true
	}
	return a.kids[0].kids[0].kids[0].k == 3
}

//lean:may_panic
func CopyLiteral() bool {
	a := &N{k: 1, kids: []*N{&N{k: 2, kids: []*N{&N{k: 3}}}}}
	copy(a.kids[0].kids, []*N{a.kids[0]})
	return a.kids[0].kids[0].kids[0].k == 3
}

//lean:may_panic
func CopyCall() bool {
	a := &N{k: 1, kids: []*N{&N{k: 2, kids: []*N{&N{k: 3}}}}}
	copy(a.kids[0].kids, ks(a))
	return a.kids[0].kids[0].kids[0].k == 3
}

//lean:may_panic
func CopyPointer() bool {
	a := &N{k: 1, kids: []*N{&N{k: 2, kids: []*N{&N{k: 3}}}}}
	p := &a.kids
	copy((*p)[0].kids, *p)
	return a.kids[0].kids[0].kids[0].k == 3
}

//lean:may_panic
func CopyAlias() bool {
	a := &N{k: 1, kids: []*N{&N{k: 2, kids: []*N{&N{k: 3}}}}}
	y := a.kids[0]
	copy(y.kids, a.kids)
	return a.kids[0].kids[0].kids[0].k == 3
}

//lean:may_panic
func CopyValue() bool {
	v := V{name: "a", sub: []V{{name: "b", sub: []V{{name: "c"}}}, {name: "d"}}}
	copy(v.sub[0].sub, v.sub)
	return len(v.sub[0].sub[0].sub) == 0
}

//lean:may_panic
func CopyItself() bool {
	v := V{name: "a", sub: []V{{name: "b", sub: []V{{name: "c"}}}, {name: "d"}}}
	copy(v.sub, []V{v})
	return len(v.sub[0].sub[0].sub) == 0
}

// The Go compiler can write v.sub before it copies v to the new element.

//lean:may_panic
func AppendItself() bool {
	v := V{name: "a", sub: []V{{name: "b", sub: []V{{name: "c"}}}, {name: "d"}}}
	v.sub = append(v.sub, v)
	return len(v.sub[2].sub) == 2
}

//lean:may_panic
func AppendSecond() bool {
	v := V{name: "a", sub: []V{{name: "b", sub: []V{{name: "c"}}}, {name: "d"}}}
	v.sub = append(v.sub, V{}, v)
	return len(v.sub[3].sub) == 2
}

//lean:may_panic
func AppendPart() bool {
	v := V{name: "a", sub: []V{{name: "b", sub: []V{{name: "c"}}}, {name: "d"}}}
	v.sub[0].sub = append(v.sub[0].sub, v.sub[0])
	return len(v.sub[0].sub[1].sub) == 1
}

func ks(n *N) []*N { return n.kids }
