// Package anyinfield uses the types of package anyopt with types of its own (issue #1618).
package anyinfield

import "example.com/multipkg/anyopt"

type Mine struct{ X int }

type Wrap struct {
	O anyopt.Opt
	V anyopt.Vals
}

func A(n int) int { return anyopt.Opt{Name: "a", Val: n}.Int() }

func B(n int) int { return anyopt.Opt{Name: "a", Val: Mine{n}}.Int() }

func C(n int) bool { _, ok := anyopt.Mk(n).Val.(anyopt.Kind); return ok }

func D(n int) anyopt.Opt { return anyopt.Opt{Name: "x", Val: Mine{n}} }

func E(n int) any { return D(n) }

func F(x any) int {
	if o, ok := x.(anyopt.Opt); ok {
		if m, ok := o.Val.(Mine); ok {
			return m.X
		}
		return 1
	}
	return 0
}

func G(n int) int { return F(E(n)) }

func H(n int) int { return anyopt.Len(anyopt.Vals{n, nil, Mine{n}}) }

func I(n int) Wrap { return Wrap{D(n), anyopt.Vals{n}} }

func J(n int) any { return anyopt.Get(anyopt.Box[any]{V: n}) }

func K(o anyopt.Opt) any { return o.Val }

func L(w Wrap) any { return w.O }

func M(n int) anyopt.Pair { return anyopt.Pair{A: D(n), M: map[string]any{"a": Mine{n}}} }
