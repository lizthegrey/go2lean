// Package stubomitted has structs with fields that hold functions, where the model leaves some of them
// out (issue #1886). Each contract has the default proof, and the one of Bad is false.
package stubomitted

type edges map[string]edge

type edge struct {
	kids edges
	n    int
}

type tree struct {
	e func(int) edges
	f func(int) int
	n int
}

type gen[T any] struct {
	e func(T) edges
	g func(T) int
	n int
}

type outer struct {
	in tree
	n  int
}

//lean:ensures result == t.n
func N(t tree) int { return t.n }

//lean:ensures result == g.n
func Gen(g gen[int]) int { return g.n }

//lean:ensures result == o.in.n
func Out(o outer) int { return o.in.n }

type plain struct {
	f func(int) int
	n int
}

//lean:requires returns(p.f(1))
//lean:ensures result == p.f(1)
func Call(p plain) int { return p.f(1) }

//lean:ensures result == t.n+1
func Bad(t tree) int { return t.n }
