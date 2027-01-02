// Package block has a data race on a variable of the package.
package block

var hits int

func worker(done chan int) {
	hits++
	done <- 1
}

// Main starts two workers.
//
//lean:system
func Main() {
	done := make(chan int, 2)
	go worker(done)
	go worker(done)
	<-done
	<-done
}
