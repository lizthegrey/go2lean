// Package input has functions with a contract that a concurrent program calls
// (issue #1279). They have the sequential model too, and so do the functions
// that they call.
package input

type item struct {
	name string
	n    int
}

//lean:ensures result == (forall i int :: 0 <= i && i < len(xs) ==> xs[i].n <= max)
func allSmall(xs []item, max int) bool {
	//lean:invariant 0 <= i && i <= len(xs)
	//lean:invariant forall j int :: 0 <= j && j < i ==> xs[j].n <= max
	//lean:decreases len(xs) - i
	for i := 0; i < len(xs); i++ {
		big := isBig(xs[i], max)
		if big {
			return false
		}
	}
	return true
}

func isBig(x item, max int) bool { return x.n > max }

// No contract: only the state machine.
func send(ch chan int, n int) {
	ch <- n
}

// Only a precondition.
//
//lean:requires n < 100
func next(n int) int { return n + 1 }

// Sequential code calls it too.
func double(n int) int { return n + n }

//lean:ensures result == n + n + n
func triple(n int) int { return double(n) + n }

// Sequential code with no contract does not need a model of send.
func Serve() {
	ch := make(chan int)
	go send(ch, 1)
	<-ch
}

//lean:system
func Run() {
	ch := make(chan int, 1)
	xs := []item{item{"a", 1}, item{"b", 2}}
	ok := allSmall(xs, 2)
	if ok {
		n := next(1)
		n = double(n)
		send(ch, n)
	}
	<-ch
}
