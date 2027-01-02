// Package lengthdep has length(p) in contracts for the structs of another package (issue #1955). Each
// contract has the default proof, and those of the functions called Bad do not.
package lengthdep

import "github.com/kitproj/go2lean/internal/diff/testdata/lengthdep/lib"

// List is another type with the same name.
type List struct{ A, B *List }

//lean:decreases length(l)
//lean:ensures true
func Own(l *List) int {
	if l == nil {
		return 0
	}
	return Own(l.A) + Own(l.B)
}

//lean:decreases length(l)
//lean:ensures true
func Sum(l *lib.List) int {
	if l == nil {
		return 0
	}
	return l.K + Sum(l.Next)
}

//lean:ensures true
func Loop(l *lib.List) int {
	n := 0
	//lean:decreases length(l)
	for l != nil {
		n += l.K
		l = l.Next
	}
	return n
}

//lean:decreases length(t)
//lean:ensures true
func Count(t *lib.Tree) int {
	if t == nil {
		return 0
	}
	n := 1
	for _, k := range t.Kids {
		n += Count(k)
	}
	return n
}

//lean:decreases length(lib)
//lean:ensures true
func Hidden(lib *lib.Node) int {
	if lib == nil {
		return 0
	}
	n := 1
	for i := range lib.Kids {
		k := lib.Kids[i]
		n += Hidden(&k)
	}
	return n
}

//lean:decreases length(c)
//lean:ensures true
func Ints(c *lib.Chain[int]) int {
	if c == nil {
		return 0
	}
	return c.V + Ints(c.Next)
}

//lean:decreases length(c)
//lean:ensures true
func Gen[T any](c *lib.Chain[T]) int {
	if c == nil {
		return 0
	}
	return 1 + Gen(c.Next)
}

//lean:decreases length(a)
//lean:ensures true
func Arrays(a *lib.Array) int {
	if a == nil {
		return 0
	}
	n := a.K
	for _, k := range a.Kids {
		n += Arrays(k)
	}
	return n
}

//lean:decreases length(r)
//lean:ensures true
func Rows[T any](r *lib.Row[T]) int {
	if r == nil {
		return 0
	}
	n := 1
	for i := range r.Kids {
		k := r.Kids[i]
		n += Rows(&k)
	}
	return n
}

//lean:requires l != nil
//lean:ensures length(l) == 1 + length(l.Next)
func Step(l *lib.List) *lib.List { return l.Next }

//lean:decreases length(l)
//lean:ensures true
func BadSame(l *lib.List) int {
	if l == nil {
		return 0
	}
	return BadSame(l)
}

//lean:requires l != nil
//lean:ensures length(l) == length(l.Next)
func BadStep(l *lib.List) *lib.List { return l.Next }
