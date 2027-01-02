// Package parampartreject has functions and callers that write memory that
// has a second name, a part of a parameter that a function returns.
package parampartreject

import "bytes"

type T struct{ s []int }

type A struct{ x [3]int }

func tail(a []int) []int { a = a[1:]; return a }

func short(a []int) []int { r := a[:1]; return r }

func same(a []int) []int { b := a; return b }

func either(a, b []int) []int {
	r := a
	if len(b) > 1 {
		r = b
	}
	return r
}

func swap(a, b []int) []int { a, b = b, a; return a }

func named(a []int) (r []int) { r = a[1:]; return }

func row(a [][]int) []int { b := a[0]; return b }

func trim(b []byte) []byte { b = bytes.TrimSpace(b); return b }

func (t T) get() []int { b := t.s; b = b[1:]; return b }

func set(a, b []int) int { a[0] = 5; return b[0] }

func WriteResult(n int) int { a := []int{1, 2, n}; r := tail(a); r[0] = 7; return a[1] }

func WriteArg(n int) int { a := []int{1, 2, n}; r := tail(a); a[1] = 7; return r[0] }

func WriteParam(a []int) { r := tail(a); r[0] = 7 }

func WriteCopied(a []int) { b := a; r := tail(b); r[0] = 7 }

func AppendPart(n int) int {
	a := []int{1, 2, n}
	r := short(a)
	r = append(r, 7)
	return a[1] + len(r)
}

func Same(n int) int { a := []int{1, 2, n}; r := same(a); a[1] = 7; return r[1] }

func Either(n int) int { a, b := []int{1, n}, []int{2, n}; r := either(a, b); b[1] = 7; return r[1] }

func Swap(n int) int { a, b := []int{1, n}, []int{2, n}; r := swap(a, b); b[0] = 7; return r[0] }

func Named(n int) int { a := []int{1, 2, n}; r := named(a); a[1] = 7; return r[0] }

func Row(n int) int { a := [][]int{{1}, {n}}; r := row(a); a[0][0] = 7; return r[0] }

func Twice(n int) int { a := []int{1, 2, n}; r := tail(tail(a)); a[2] = 7; return r[0] }

func Trim(n int) byte { a := []byte(" ab"); r := trim(a); a[1] = byte(n); return r[0] }

func Method(n int) int { t := T{s: []int{1, 2, n}}; r := t.get(); t.s[1] = 7; return r[0] }

func Args(n int) int { a := []int{1, n}; return set(a, same(a)) }

func Store(t *T, a []int) { t.s = tail(a) }

func WriterVar(a []int) []int { a[0] = 1; a = a[1:]; return a }

func WriterPart(a []int) []int { r := a[1:]; r[0] = 1; return r }

func Copy(a, c []int) []int { b := a[1:]; copy(b, c); return b }

func Deferred(a []int) []int { b := a[1:]; defer set(b, b); return b }

// A write of other memory in the same function, before the return.
func WriterField(t *T, a []int) []int {
	t.s = nil
	a = a[1:]
	return a
}

func WriterMap(m map[int]int, a []int) []int {
	m[1] = 2
	a = a[1:]
	return a
}

// A copy of a parameter that the function writes before.
func WriterCopy(a []int) int {
	a[0] = 1
	b := a
	return b[0]
}

func Rows(a [][]int) [][]int { a = a[1:]; return a }

var table = []int{1, 2, 3}

func Global() []int { b := table; b = b[1:]; return b }

func Array(p *A) []int { b := p.x[:]; return b }
