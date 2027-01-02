// Package input has calls of the functions of the package in expressions: each
// one is an instruction before the one of the expression.
package input

import "sync/atomic"

func add(a, b int) int { return a + b }

func pos(a int) bool { return a > 0 }

func list(a int) []int {
	xs := []int{a}
	return xs
}

func handle(n *atomic.Int64) *atomic.Int64 { return n }

//lean:system
func Expressions() {
	if pos(1) && add(1, add(2, 3)) == 6 || pos(-1) {
		return
	}
	for i := add(0, 1); i < add(1, 1); i = add(i, 1) {
	}
	xs := append(list(1), add(1, 2))
	xs[add(0, 1)] = len(list(2))
	xs[0] = list(3)[add(0, 0)]
}

//lean:system
func Statements() {
	var n atomic.Int64
	ch := make(chan int, 1)
	go func(v int) { ch <- v }(add(1, 1))
	handle(&n).Add(1)
	select {
	case ch <- add(1, 2):
	default:
	}
}
