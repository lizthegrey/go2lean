//go:build go1.21

package lib

// Each has one variable i for all the iterations, as before Go 1.22.
func Each(ch chan int) {
	for i := 0; i < 2; i++ {
		go func() { ch <- i }()
	}
}
