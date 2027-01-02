// Package statestop has a call where the model stops and Go returns: the state of the
// model starts again, and the one of Go does not, so each variable can differ after it, also
// one that the call does not use (issue #866).
package statestop

var count, cuts int

func Inc() { count++ }

func Count() int { return count }

// Cut reslices past the length for k&3 > 1, which the model does not know.
func Cut(k int) int {
	cuts++
	ys := make([]int, 1, 4)
	ys = ys[:k&3]
	return len(ys)
}

func Cuts() int { return cuts }
