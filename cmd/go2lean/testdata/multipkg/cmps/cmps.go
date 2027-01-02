// Package cmps has functions that another package uses as values.
package cmps

//lean:ensures result == (a < b)
func Less(a, b int) bool { return a < b }

type T struct{ N int }

//lean:ensures result == t.N
func (t T) Get(a int) int { return t.N }

//lean:ensures result == 7
func Seven() int { return 7 }

//lean:ensures r == a && ok
func Two(a int) (r int, ok bool) { return a, true }

//lean:requires len(s) > 0
//lean:ensures true
func Put(s []int) { s[0] = 1 }

var n int

//lean:ensures true
func Count(a int) int { n ^= a; return n }

//lean:ensures true
func Len(xs ...int) int { return len(xs) }

//lean:ensures true
func Same[T any](x T) T { return x }

//lean:ensures true
func Nothing(a int) {}

//lean:ensures true
func Stop() { recover() }

func Waits(c chan int) int { return <-c }
