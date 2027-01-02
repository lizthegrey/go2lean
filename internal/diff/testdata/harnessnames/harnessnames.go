// Package harnessnames declares names that Lean has too. The harness uses the
// ones of Lean.
package harnessnames

type List struct{ N int }

type Nat struct{ Text string }

func Array(xs []int, s string) (int, string) {
	if len(xs) == 0 {
		return -1, s
	}
	return xs[0], s
}

func Len(l List, n Nat) int { return l.N + len(n.Text) }
