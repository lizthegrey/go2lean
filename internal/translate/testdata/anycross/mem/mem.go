// Package mem has functions that keep the memory of a value in an any.
package mem

type Box struct{ S []int }

func Id(x any) any { return x }

func Wrap(b Box) any { return b }

func Set(x any) {
	if b, ok := x.(Box); ok && len(b.S) > 0 {
		b.S[0] = 9
	}
}

func Pair(x any) (any, any) { return x, x }

func First(x any) int {
	if b, ok := x.(Box); ok && len(b.S) > 0 {
		return b.S[0]
	}
	return -1
}
