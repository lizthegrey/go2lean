// Package useomits uses the fields of omits.S that its model has.
package useomits

import "example.com/multipkg/omits"

//lean:requires s.N < 100
//lean:ensures result == s.N+1
func Next(s omits.S) int { return s.N + 1 }

//lean:ensures result.N == n
func Make(n int) omits.S { return omits.S{N: n} }

//lean:requires s != nil
//lean:ensures s.N == n
func Put(s *omits.S, n int) { s.N = n }

// Number has no such value in its parameters and results: run-diff tests it.
func Number(n int) int {
	s := omits.Make(n)
	s.Set(n + 1)
	return s.Twice()
}

//lean:requires k.N < 100
//lean:ensures result == k.N+1
func NextKid(k omits.Kid) int { return k.N + 1 }

// Grow writes the field Kids of a struct of another package, which that package writes too.
func Grow(n int) (int, int) {
	t := &omits.Tree{N: n, Kids: []*omits.Tree{&omits.Tree{N: 1}}}
	t.Kids = append(t.Kids, &omits.Tree{N: n})
	t.Add(2)
	return len(t.Kids), t.N
}
