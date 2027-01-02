// Package anyshow gives an any with a type that fmt prints in its own way: run-diff
// compares the dynamic type and the fields (issue #1649).
package anyshow

import "errors"

type S struct{ A int }

func (s S) String() string { return "s" }

type Kind uint8

func (k Kind) String() string { return "kind" }

type hid struct {
	k    Kind
	s    S
	list []Kind
	p    *int
	e    error
	f    float64
}

func Str(n int) any { return S{n} }

func Hid(n int, k Kind) any { return hid{k: k, s: S{n}, list: []Kind{k, 1}, f: 1.5} }

func Ptr(p *int) any { return hid{p: p, e: errors.New("e")} }

func List(n int, k Kind) []any { return []any{S{n}, k, n, int64(n), "a\n", nil, errors.New("x")} }

func Map(n int, k Kind) map[string]any { return map[string]any{"b": S{n}, "a": k, "c": nil} }

func Same(x any) any { return x }

func Set(n int, k Kind) map[string]any {
	m := map[string]any{}
	m["b"] = S{n}
	m["a"] = k
	return m
}

type E struct{ N int }

func (e E) Error() string { return "e" }

func Errs(n int) map[int]error { return map[int]error{1: E{n}, 0: errors.New("x"), 2: nil} }
