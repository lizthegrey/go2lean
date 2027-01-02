package syschanptrreject

import "sync"

type node struct {
	mu sync.Mutex
	n  int
}

type locks struct{ a, b sync.Mutex }

func use(p *node) { p.n++ }

func give(ch chan *node) *node { return <-ch }

//lean:system
func Expressions() {
	ch := make(chan *node, 4)
	ch <- &node{}
	(<-ch).n = 1
	use(<-ch)
	(<-ch).mu.Lock()
	x := (<-ch).n
	_ = x
	if <-ch == nil {
		return
	}
	other := make(chan *node, 1)
	other <- <-ch
	m := map[string]*node{"a": <-ch}
	_ = m
	a, b := <-ch, <-ch
	_, _ = a, b
	go use(<-ch)
}

//lean:system
func Result() {
	p := give(make(chan *node))
	p.n = 1
}

//lean:system
func Locks() {
	a := make(chan *locks)
	b := make(chan node)
	c := make(chan **node)
	d := make(chan []*node)
	_, _, _, _ = a, b, c, d
}

// The value of a receive from a buffered channel with two receivers (#1348).
//
//lean:system
func TwoReceivers() {
	ch := make(chan *node, 2)
	x := 0
	p := &node{}
	ch <- p
	ch <- nil
	go func() {
		x = 1
		<-ch
	}()
	q := <-ch
	if q == nil {
		x = 2
	}
	_ = x
}

//lean:system
//lean:always p.n >= 0
func Always() {
	ch := make(chan *node, 1)
	ch <- &node{}
	p := <-ch
	p.n = 1
}

//lean:system
func Captured() {
	ch := make(chan *node, 2)
	ch <- &node{}
	p := <-ch
	done := make(chan int)
	go func() {
		p = <-ch
		done <- 1
	}()
	<-done
	p.n = 1
}
