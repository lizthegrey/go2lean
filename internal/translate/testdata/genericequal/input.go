// Package genericequal has calls of generic functions in code that is left out of the
// model, with types whose == is an equality, and of one that has no == (issue #1778).
package genericequal

import "cmp"

func wait() {
	c := make(chan int, 1)
	c <- 1
	<-c
}

//lean:ensures r
func Same[T comparable](a T) (r bool) { return a == a }

//lean:ensures r
func Ordered[T cmp.Ordered](a T) (r bool) { return a <= a }

//lean:ensures result == 1
func One[T any](a T) int { return 1 }

type pair struct {
	n int
	s string
}

func through[P comparable](x P) bool { wait(); return Same(x) }

func Calls(n int, s string, p *float64, c chan float64) bool {
	wait()
	return Same(n) && Same(s) && Same(pair{n, s}) && Same([2]int{n}) && Same(p) && Same(c) &&
		Ordered(n) && Ordered(s) && through(n) && One(1.5) == 1 && One[any](n) == 1
}

type box[K comparable] struct{ x K }

func (b box[K]) check() bool { wait(); return Same(b.x) }

func CallMethod(n int) bool { return box[int]{n}.check() && box[*float64]{nil}.check() }
