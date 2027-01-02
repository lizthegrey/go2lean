// Package omittedfield has structs with a field that go2lean has no model for: the model has
// the other fields, and the code that does not see the omitted one translates (issue #1789).
package omittedfield

import "io"

type S struct {
	N    int
	w    io.Writer
	L    []int
	Tags map[string]int
}

// In has an S in it, and G can have one as its type argument.
type In struct {
	S  S
	Ss []S
}

type G[T any] struct {
	V T
	r io.Reader
}

//lean:ensures result == s.N
func Read(s S) int { return s.N }

//lean:ensures result.N == n && len(result.L) == 0
func Make(n int) S { return S{N: n} }

//lean:ensures result.N == 0
func Zero() S { var s S; return s }

//lean:requires s != nil
//lean:ensures s.N == n
func Set(s *S, n int) { s.N = n }

//lean:ensures result.N == s.N+1
func Copy(s S) S { t := S{N: s.N}; t.N++; return t }

//lean:ensures result == 3
func Call() int { return Read(Make(3)) }

//lean:ensures result == (s == nil)
func IsNil(s *S) bool { return s == nil }

func Inside(x In) int {
	n := x.S.N
	for _, s := range x.Ss {
		n += s.N
	}
	return n
}

func Generic(g G[int]) int { return g.V }

func Element(m map[int]S, k int) int { return m[k].N }

func (s S) Method() int { return s.N }

func (s S) Calls() int { return s.Method() }

// The other fields of a struct with a field of a generic type at S.
type Held struct {
	b Cell[S]
	N int
}

type Cell[T any] struct{ v T }

//lean:ensures result == h.N
func HeldN(h Held) int { return h.N }
