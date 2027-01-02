package sysrecvlist

// Programs like those of sysrecvlistreject, where the two goroutines receive
// from different channels of a list that does not change (issue #1348).

type pair struct{ a, b chan int }

func second(p pair, x *int, done chan<- int) {
	*x = 1
	<-p.b
	done <- 1
}

//lean:system
func Fields() {
	x := 0
	done := make(chan int)
	a, b := make(chan int, 2), make(chan int, 2)
	a <- 1
	a <- 2
	b <- 1
	p := pair{a, b}
	go second(p, &x, done)
	v := <-p.a
	if v == 2 {
		x = 2
	}
	<-done
}

func from(ch <-chan int, x *int, done chan<- int) {
	*x = 1
	<-ch
	done <- 1
}

//lean:system
func Elements() {
	x := 0
	done := make(chan int)
	a, b := make(chan int, 2), make(chan int, 2)
	a <- 1
	a <- 2
	b <- 1
	cs := []chan int{b, a}
	go from(cs[0], &x, done)
	v := <-a
	if v == 2 {
		x = 2
	}
	<-done
}
