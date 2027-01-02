// Package nilchan sends on a nil channel: Go blocks forever (issue #185).
package sysnilchan

// same has a result with no name, which needs no zero value.
func same(c chan int) chan int { return c }

// Run deadlocks at the send on d. The model must not take d for c, the
// first channel of the program.
//
//lean:system
func Run() {
	c := make(chan int, 1)
	c = same(c)
	var d chan int
	d <- 1
	<-c
}
