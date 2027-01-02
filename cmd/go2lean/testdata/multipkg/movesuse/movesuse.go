// Package movesuse gives package moves a value whose String method writes N. Each function
// gives N back, so a call of the method that the model does not have is a different result.
package movesuse

import "example.com/multipkg/moves"

var N int

type Loud int

func (l Loud) String() string { N++; return "loud" }

func Size(n int) int { return moves.Size(Loud(n)) + N }

func List(n int) int {
	l := &moves.List{}
	l.Add(Loud(n))
	l.Add(Loud(n))
	return 10*l.Size() + N
}

func Id(n int) int {
	v, ok := moves.Id(Loud(n)).(Loud)
	if ok {
		return int(v) + N
	}
	return N
}

func Mk(n int) int { return int(moves.Mk(Loud(n)).V) + N }
