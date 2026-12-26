// Package contractnames has contracts whose parameters, results and fields
// have the names of functions and methods that no contract reaches and that
// do not translate. They stay out of the model.
package contractnames

type box struct{ size int }

type queue struct{ c chan int }

func (q *queue) size() { <-q.c }

// Valid is in the model, as the contract of Size calls it.
//
//lean:def 0 ≤ b.size.toInt
func (b box) Valid() bool { return b.size >= 0 }

func n(c chan int) { <-c }

func r(c chan int) { <-c }

// Size names a field, a parameter and a result.
//
//lean:requires b.Valid() && 0 <= n
//lean:ensures r == b.size && 0 <= n
func Size(b box, n int) (r int) { return b.size }
