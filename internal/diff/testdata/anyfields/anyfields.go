// Package anyfields has an any in a struct, a named type and a map (issue #1618).
package anyfields

import "errors"

type Kind int

type Opt struct {
	Name string
	Val  any
}

type Vals []any

type Tree struct {
	O  Opt
	Os []Opt
	M  map[string]any
	P  *Opt
}

type Raw struct{ X any }

func New(n int) Opt { return Opt{"a", n} }

func Get(o Opt) int {
	if v, ok := o.Val.(int); ok {
		return v
	}
	return -1
}

func Set(o Opt, k Kind) Opt { o.Val = k; return o }

func Nil(o Opt) bool { return o.Val == nil }

func Wrap(o Opt) any { return o }

func Back(x any) any {
	if o, ok := x.(Opt); ok {
		return o.Val
	}
	return nil
}

func Many(n int, k Kind) Vals { return Vals{n, k, Opt{"b", k}, nil, errors.New("e")} }

func Tr(o Opt) Tree { return Tree{O: o, Os: []Opt{o, {}}, M: map[string]any{"x": o.Val}} }

func Deep(n int) Raw { return Raw{Raw{Raw{n}}} }

func Upd(p *Opt, n int) { p.Val = n }

func Sw(o Opt) int {
	switch v := o.Val.(type) {
	case int:
		return v
	case Kind:
		return int(v) + 1
	case Opt:
		return 3
	}
	return 0
}

// Same is one value in two places.
func Same(o Opt) (Opt, any) { return o, o.Val }

func Append(vs Vals, x any) Vals { return append(vs, x) }

func Range(vs Vals) int {
	n := 0
	for _, v := range vs {
		if k, ok := v.(Kind); ok {
			n += int(k)
		}
	}
	return n
}

func Field(n int) any { return Opt{Val: Opt{Val: Kind(n)}} }

func Err(o Opt) bool { _, ok := o.Val.(error); return ok }
