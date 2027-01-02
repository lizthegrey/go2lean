package condcallsheap

//lean:may_panic
func mk(n, i int) *It {
	a := &Node{v: 1}
	b := &Node{next: a}
	a.next = b
	return &It{n: a, N: n % 25, I: i % 25}
}

//lean:may_panic
func WLoop(tn, ti int8) (int, int) {
	t := mk(int(tn), int(ti))
	r0 := Loop(t)
	return r0, t.I*100 + t.n.v*10 + t.n.next.v
}

//lean:may_panic
func WLoopAnd(tn, ti int8, k int8) (int, int, int) {
	t := mk(int(tn), int(ti))
	r0, r1 := LoopAnd(t, int(k))
	return r0, r1, t.I*100 + t.n.v*10 + t.n.next.v
}

//lean:may_panic
func WLoopOr(tn, ti int8, k int8) (int, int, int) {
	t := mk(int(tn), int(ti))
	r0, r1 := LoopOr(t, int(k))
	return r0, r1, t.I*100 + t.n.v*10 + t.n.next.v
}

//lean:may_panic
func WLoopNot(tn, ti int8, k int8) (int, int, int) {
	t := mk(int(tn), int(ti))
	r0, r1 := LoopNot(t, int(k))
	return r0, r1, t.I*100 + t.n.v*10 + t.n.next.v
}

//lean:may_panic
func WLoopMix(tn, ti int8, k int8) (int, int, int) {
	t := mk(int(tn), int(ti))
	r0, r1 := LoopMix(t, int(k))
	return r0, r1, t.I*100 + t.n.v*10 + t.n.next.v
}

//lean:may_panic
func WLoopAfter(tn, ti int8, k int8) (int, int, int) {
	t := mk(int(tn), int(ti))
	r0, r1 := LoopAfter(t, int(k))
	return r0, r1, t.I*100 + t.n.v*10 + t.n.next.v
}

//lean:may_panic
func WPost(tn, ti int8, k int8) (int, int, int) {
	t := mk(int(tn), int(ti))
	r0, r1 := Post(t, int(k))
	return r0, r1, t.I*100 + t.n.v*10 + t.n.next.v
}

//lean:may_panic
func WRet(tn, ti int8, k int8) (int, int) {
	t := mk(int(tn), int(ti))
	r0 := Ret(t, int(k))
	return r0, t.I*100 + t.n.v*10 + t.n.next.v
}

//lean:may_panic
func WNested(tn, ti int8, un, ui int8) (int, int, int, int, int) {
	t := mk(int(tn), int(ti))
	u := mk(int(un), int(ui))
	r0, r1, r2 := Nested(t, u)
	return r0, r1, r2, t.I*100 + t.n.v*10 + t.n.next.v, u.I*100 + u.n.v*10 + u.n.next.v
}

//lean:may_panic
func WLabel(tn, ti int8, un, ui int8) (int, int, int, int, int) {
	t := mk(int(tn), int(ti))
	u := mk(int(un), int(ui))
	r0, r1, r2 := Label(t, u)
	return r0, r1, r2, t.I*100 + t.n.v*10 + t.n.next.v, u.I*100 + u.n.v*10 + u.n.next.v
}

//lean:may_panic
func WIfAnd(tn, ti int8, b bool) (int, int) {
	t := mk(int(tn), int(ti))
	r0 := IfAnd(t, b)
	return r0, t.I*100 + t.n.v*10 + t.n.next.v
}

//lean:may_panic
func WIfInit(tn, ti int8, k int8) (int, int) {
	t := mk(int(tn), int(ti))
	r0 := IfInit(t, int(k))
	return r0, t.I*100 + t.n.v*10 + t.n.next.v
}

//lean:may_panic
func WIfElse(tn, ti int8, k int8) (int, int) {
	t := mk(int(tn), int(ti))
	r0 := IfElse(t, int(k))
	return r0, t.I*100 + t.n.v*10 + t.n.next.v
}

//lean:may_panic
func WIfDeep(tn, ti int8, a bool, b bool) (int, int) {
	t := mk(int(tn), int(ti))
	r0 := IfDeep(t, a, b)
	return r0, t.I*100 + t.n.v*10 + t.n.next.v
}

//lean:may_panic
func WRetOr(tn, ti int8, b bool) (bool, int) {
	t := mk(int(tn), int(ti))
	r0 := RetOr(t, b)
	return r0, t.I*100 + t.n.v*10 + t.n.next.v
}

//lean:may_panic
func WRetNot(tn, ti int8, b bool) (bool, int) {
	t := mk(int(tn), int(ti))
	r0 := RetNot(t, b)
	return r0, t.I*100 + t.n.v*10 + t.n.next.v
}

//lean:may_panic
func WNamed(tn, ti int8, b bool) (bool, int) {
	t := mk(int(tn), int(ti))
	r0 := Named(t, b)
	return r0, t.I*100 + t.n.v*10 + t.n.next.v
}

//lean:may_panic
func WDefine(tn, ti int8, b bool) (int, int) {
	t := mk(int(tn), int(ti))
	r0 := Define(t, b)
	return r0, t.I*100 + t.n.v*10 + t.n.next.v
}

//lean:may_panic
func WPanics(tn, ti int8, xs []int, k int8) (int, int) {
	t := mk(int(tn), int(ti))
	r0 := Panics(t, xs, int(k))
	return r0, t.I*100 + t.n.v*10 + t.n.next.v
}

//lean:may_panic
func WPanicLoop(tn, ti int8, xs []int) (int, int) {
	t := mk(int(tn), int(ti))
	r0 := PanicLoop(t, xs)
	return r0, t.I*100 + t.n.v*10 + t.n.next.v
}

//lean:may_panic
func WNum(tn, ti int8, k int8) (int, int) {
	t := mk(int(tn), int(ti))
	r0 := Num(t, int(k))
	return r0, t.I*100 + t.n.v*10 + t.n.next.v
}

//lean:may_panic
func WSwitch(tn, ti int8, k int8) (int, int) {
	t := mk(int(tn), int(ti))
	r0 := Switch(t, int(k))
	return r0, t.I*100 + t.n.v*10 + t.n.next.v
}

//lean:may_panic
func WSlice(xs []int, k int8) (int, int) {
	r0, r1 := Slice(xs, int(k))
	return r0, r1
}
