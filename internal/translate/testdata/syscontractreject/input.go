// Package input has contracts with no sequential model.
package input

// Go sends on a channel here, so the contract has no model.
//
//lean:ensures result == n
func send(ch chan int, n int) int {
	ch <- n
	return n
}

//lean:ensures true
//lean:system
func Run() {
	ch := make(chan int, 1)
	n := send(ch, 1)
	_ = n
}
