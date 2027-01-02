// Package mayblocksystem has //lean:may_block in a //lean:system program,
// where it would say nothing (issue #1140).
package mayblocksystem

import "sync"

//lean:may_block
func spin(n int) {
	for n != 0 {
		n -= 2
	}
}

//lean:system
//lean:may_block
func Run() {
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		spin(4)
		wg.Done()
	}()
	wg.Wait()
}
