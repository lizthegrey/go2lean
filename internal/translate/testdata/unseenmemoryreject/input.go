// Package unseenmemoryreject has functions that give the memory of a package-level variable
// to a function value that go2lean does not see: it can write the variable, which is a
// constant of the model (issue #1351).
package unseenmemoryreject

import "slices"

var (
	arr  [1]byte
	sl   = []byte{0}
	rows = [][]byte{{0}}
	mp   = map[int]int{1: 0}
)

func write(s []byte) { s[0] = 7 }

type holder struct{ f func([]byte) }

type table struct{ b []byte }

func param(f func([]byte)) {
	if f != nil {
		f(arr[:])
	}
}

func local(f func([]byte)) {
	if f != nil {
		b := sl
		f(b)
	}
}

func mapped(f func(map[int]int)) {
	if f != nil {
		f(mp)
	}
}

func row(f func([]byte)) {
	if f == nil {
		return
	}
	for _, b := range rows {
		f(b)
	}
}

func library(f func([]byte) bool) int {
	if f == nil {
		return 0
	}
	return slices.IndexFunc(rows, f)
}

func field(h holder) {
	if h.f != nil {
		h.f(arr[:])
	}
}

func elem(fs []func([]byte)) {
	for _, f := range fs {
		if f != nil {
			f(arr[:])
		}
	}
}

func inStruct(f func(table)) {
	if f != nil {
		f(table{sl})
	}
}

func call(f func([]byte), b []byte) {
	if f != nil {
		f(b)
	}
}

func helper(f func([]byte)) { call(f, arr[:]) }

func inLiteral(f func([]byte)) {
	if f != nil {
		h := func(s []byte) { f(s) }
		h(arr[:])
	}
}

func generic[A any](f func([]byte, A), a A) {
	if f != nil {
		f(arr[:], a)
	}
}

// noArg gives its parameter no memory, but helper does.
func noArg(f func([]byte)) { helper(f) }

// asValue calls helper through a variable.
//
//lean:ensures true
func asValue(f func([]byte)) {
	h := helper
	h(f)
}

type counts struct{ m map[int]int }

var cnt = counts{map[int]int{1: 0}}

func (c counts) each(f func(map[int]int)) {
	if f != nil {
		f(c.m)
	}
}

// methodValue gives c.m to f through a method value.
//
//lean:ensures true
func methodValue(f func(map[int]int)) {
	h := cnt.each
	h(f)
}

type runner interface{ run(f func([]byte)) }

type direct struct{ n int }

// run has a caller that go2lean does not translate: set calls it through runner.
func (d direct) run(f func([]byte)) {
	if f != nil {
		f(arr[:])
	}
}

//lean:trusted
func made() func([]byte) { return write }

func fromTrusted() {
	f := made()
	if f != nil {
		f(arr[:])
	}
}

// pass gives the memory of its caller to a function from a trusted one.
func pass(b []byte) {
	f := made()
	if f != nil {
		f(b)
	}
}

func named() { call(pass, arr[:]) }

func wrap(f func([]byte)) func([]byte) { return func(s []byte) { f(s) } }

// wrapped gives arr to f through the literal of wrap.
func wrapped(f func([]byte)) {
	if f != nil {
		g := wrap(f)
		g(arr[:])
	}
}

func wrappedArg(f func([]byte)) {
	if f != nil {
		call(wrap(f), arr[:])
	}
}

func wrapAny[S any](f func(S)) func(S) { return func(s S) { f(s) } }

func wrappedAny(f func([]byte)) {
	if f != nil {
		g := wrapAny(f)
		g(arr[:])
	}
}

func (h holder) pass(s []byte) {
	if h.f != nil {
		h.f(s)
	}
}

func bound(f func([]byte)) func([]byte) { return holder{f}.pass }

func wrappedMethod(f func([]byte)) {
	g := bound(f)
	g(arr[:])
}

// pick gives back a literal that runs a function from a trusted one.
func pick() func([]byte) {
	return func(s []byte) {
		if f := made(); f != nil {
			f(s)
		}
	}
}

func picked() {
	f := pick()
	f(arr[:])
}

func byRunner(r runner, f func([]byte)) {
	if r != nil {
		r.run(f)
	}
}

func typeSwitch(f func([]byte)) {
	var v any = sl
	switch v := v.(type) {
	case []byte:
		if f != nil {
			f(v)
		}
	}
}

func copied(f func([]byte)) {
	rs := make([][]byte, 1)
	copy(rs, rows)
	if f != nil {
		f(rs[0])
	}
}

func put(h *table, b []byte) { h.b = b }

func stored(f func([]byte)) {
	var h table
	put(&h, sl)
	if f != nil {
		f(h.b)
	}
}

type putter interface{ put(h *table, b []byte) }

type plain struct{}

func (plain) put(h *table, b []byte) { h.b = b }

func storedBy(p putter, f func([]byte)) {
	var h table
	if p != nil {
		p.put(&h, sl)
	}
	if f != nil {
		f(h.b)
	}
}

func sent(f func([]byte)) {
	ch := make(chan []byte, 1)
	ch <- sl
	b := <-ch
	if f != nil {
		f(b)
	}
}

func callEach(f func([]byte), bs ...[]byte) {
	for _, b := range bs {
		if f != nil {
			f(b)
		}
	}
}

func variadic(f func([]byte)) { callEach(f, nil, arr[:]) }

func open[S any](x S, visit func(S, []byte)) {
	if visit != nil {
		visit(x, arr[:])
	}
}

// inVar is the first value of a package-level variable, which set calls (issue #1377).
func inVar(f func([]byte)) {
	if f != nil {
		f(arr[:])
	}
}

var hook = inVar

//lean:trusted
func set() {
	hook(write)
	open(1, func(_ int, s []byte) { s[0] = 7 })
	wrapped(write)
	wrappedArg(write)
	wrappedAny(write)
	wrappedMethod(write)
	byRunner(direct{}, write)
	typeSwitch(write)
	copied(write)
	stored(write)
	storedBy(plain{}, write)
	sent(write)
	variadic(write)
	var r runner = direct{}
	r.run(write)
	asValue(write)
	methodValue(func(m map[int]int) { m[1] = 7 })
	param(write)
	local(write)
	mapped(func(m map[int]int) { m[1] = 7 })
	row(write)
	library(func(s []byte) bool { s[0] = 7; return true })
	field(holder{write})
	elem([]func([]byte){write})
	inStruct(func(h table) { h.b[0] = 7 })
	helper(write)
	inLiteral(write)
	generic(func(s []byte, n int) { s[0] = byte(n) }, 7)
	noArg(write)
}

// Exported is for callers of other packages.
//
//lean:ensures true
func Exported(f func([]byte)) {
	if f != nil {
		f(sl)
	}
}

// F gives 7 in Go: set writes arr.
//
//lean:ensures r == 0
func F() (r byte) {
	set()
	fromTrusted()
	named()
	picked()
	inVar(func(s []byte) { _ = len(s) })
	direct{}.run(nil)
	return arr[0]
}
