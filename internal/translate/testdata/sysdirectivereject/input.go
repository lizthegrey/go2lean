// Package input has //lean: comments that say nothing about a concurrent
// program (issue #1279).
package input

//lean:ensure result == 9
func typo(n int) int { return n }

//lean:ensures	result == 9
func tab(n int) int { return n }

//lean:always n > 100
func always(n int) int { return n }

//lean:trusted
func trusted(n int) int { return n }

//lean:decreases n
func decreases(n int) int { return n }

//lean:system
//lean:trusted
//lean:requires false
//lean:ensure false
//lean:always n >= 0
//lean:terminates
func Run() {
	n := typo(1)
	n = tab(n)
	n = always(n)
	n = trusted(n)
	n = decreases(n)
	ch := make(chan int, 1)
	ch <- n
}
