// Package chanptr has channels of pointers to structs in concurrent programs:
// the pointer keeps its identity on the way, a closed channel gives nil, and a
// use of nil panics where Go panics (#928).
package chanptr

import "sync"

type node struct {
	mu sync.Mutex
	n  int
	s  string
	in inner
}

type inner struct {
	mu sync.RWMutex
	k  int
}

func (n *node) set(v int) {
	n.mu.Lock()
	n.n = v
	n.mu.Unlock()
}

func (n *node) get() int {
	n.mu.Lock()
	defer n.mu.Unlock()
	return n.n
}

func want(ok bool) {
	if !ok {
		panic("want")
	}
}

// The pointer from the channel is the one that went in.
//
//lean:system
func IdentityOK() {
	p := &node{n: 1}
	q := &node{n: 2}
	ch := make(chan *node, 2)
	ch <- p
	ch <- q
	r := <-ch
	r.n += 10
	want(r == p && r != q && p.n == 11 && q.n == 2)
	r = <-ch
	r.in.k = 7
	want(r == q && q.in.k == 7 && p.in.k == 0)
}

// Each form of a value that goes in.
//
//lean:system
func ValuesOK() {
	ch := make(chan *node, 6)
	m := map[string]*node{"a": {n: 3}}
	ch <- &node{n: 1}
	ch <- new(node)
	ch <- nil
	ch <- m["a"]
	ch <- m["none"]
	var c node
	ch <- &c
	p := <-ch
	want(p.n == 1)
	p = <-ch
	want(p != nil && p.n == 0)
	p = <-ch
	want(p == nil)
	p = <-ch
	p.n++
	want(m["a"].n == 4 && p == m["a"])
	p = <-ch
	want(p == nil)
	p = <-ch
	p.n = 9
	want(c.n == 9)
}

//lean:system
func ClosedOK() {
	ch := make(chan *node, 1)
	ch <- &node{n: 1}
	close(ch)
	p, ok := <-ch
	want(ok && p.n == 1)
	p, ok = <-ch
	want(!ok && p == nil)
	q := <-ch
	want(q == nil)
	_, ok = <-ch
	want(!ok)
	<-ch
	_ = <-ch
}

// A nil pointer that the program sends has ok.
//
//lean:system
func SentNilOK() {
	ch := make(chan *node, 1)
	ch <- nil
	p, ok := <-ch
	want(ok && p == nil)
}

//lean:system
func RangeOK() {
	ch := make(chan *node)
	a := &node{n: 1}
	go func() {
		ch <- a
		ch <- &node{n: 5}
		close(ch)
	}()
	sum := 0
	for p := range ch {
		p.n++
		sum += p.n
	}
	want(sum == 8 && a.n == 2)
}

//lean:system
func RangeAssignOK() {
	ch := make(chan *node, 2)
	a := &node{n: 1}
	ch <- &node{n: 3}
	ch <- a
	close(ch)
	p := &node{n: 9}
	for p = range ch {
		p.n++
	}
	want(p == a && a.n == 2)
}

//lean:system
func RangeNothingOK() {
	ch := make(chan *node, 2)
	ch <- nil
	ch <- nil
	close(ch)
	n := 0
	for range ch {
		n++
	}
	for _ = range ch {
		n++
	}
	want(n == 2)
}

//lean:system
func SelectOK() {
	a, b := make(chan *node, 1), make(chan *node, 1)
	x := &node{n: 1}
	a <- x
	select {
	case p := <-a:
		p.n = 2
	case p, ok := <-b:
		want(ok && p == nil)
	}
	want(x.n == 2)
	close(b)
	select {
	case p := <-a:
		p.n = 3
	case p, ok := <-b:
		want(!ok && p == nil)
	}
	q := x
	var ok bool
	select {
	case q, ok = <-b:
	}
	want(q == nil && !ok)
	select {
	case a <- x:
	case <-a:
		panic("empty")
	}
	select {
	case q = <-a:
	default:
		panic("full")
	}
	want(q == x)
}

//lean:system
func MapEntryOK() {
	ch := make(chan *node, 3)
	x := &node{n: 1}
	m := map[string]*node{}
	ch <- x
	p := <-ch
	m["a"] = p
	m["a"].n++
	want(x.n == 2 && m["a"] == x)
}

func add(ch <-chan *node, wg *sync.WaitGroup) {
	defer wg.Done()
	for p := range ch {
		p.set(p.get() + 1)
	}
}

func feed(ch chan<- *node, p *node) {
	ch <- p
	close(ch)
}

//lean:system
func WorkerOK() {
	var wg sync.WaitGroup
	ch := make(chan *node)
	p := &node{n: 4}
	wg.Add(1)
	go add(ch, &wg)
	feed(ch, p)
	wg.Wait()
	want(p.n == 5)
}

// The lock comes with the pointer.
//
//lean:system
func LockOK() {
	ch := make(chan *node)
	p := &node{}
	done := make(chan int)
	go func() {
		q := <-ch
		q.mu.Lock()
		q.n++
		q.mu.Unlock()
		done <- 1
	}()
	ch <- p
	p.mu.Lock()
	p.n++
	p.mu.Unlock()
	<-done
	want(p.n == 2)
}

// The sender writes after it gave the pointer away.
//
//lean:system
func SendThenWriteRace() {
	ch := make(chan *node)
	p := &node{}
	done := make(chan int)
	go func() {
		q := <-ch
		q.n = 1
		done <- 1
	}()
	ch <- p
	p.n = 2
	<-done
}

//lean:system
func WriteThenSendOK() {
	ch := make(chan *node)
	p := &node{}
	go func() {
		p.n = 1
		ch <- p
	}()
	q := <-ch
	want(q.n == 1)
	q.n = 2
}

//lean:system
func OtherLockRace() {
	ch := make(chan *node)
	p := &node{}
	done := make(chan int)
	go func() {
		q := <-ch
		q.in.mu.Lock()
		q.n = 1
		q.in.mu.Unlock()
		done <- 1
	}()
	ch <- p
	p.mu.Lock()
	p.n = 2
	p.mu.Unlock()
	<-done
}

//lean:system
func HeldLockDeadlock() {
	ch := make(chan *node, 1)
	p := &node{}
	p.mu.Lock()
	ch <- p
	q := <-ch
	q.mu.Lock()
}

//lean:system
func ClosedReadPanic() {
	ch := make(chan *node)
	close(ch)
	p := <-ch
	want(p.n == 0)
}

//lean:system
func ClosedLockPanic() {
	ch := make(chan *node)
	other := &node{}
	other.mu.Lock()
	close(ch)
	p, _ := <-ch
	p.mu.Lock()
}

//lean:system
func ClosedMethodPanic() {
	ch := make(chan *node)
	close(ch)
	select {
	case p := <-ch:
		p.set(1)
	}
}

//lean:system
func SentNilPanic() {
	ch := make(chan *node, 1)
	ch <- nil
	close(ch)
	for p := range ch {
		p.n++
	}
}

//lean:system
func SendClosedPanic() {
	ch := make(chan *node, 1)
	close(ch)
	ch <- &node{}
}

//lean:system
func NilChannelDeadlock() {
	var ch chan *node
	p := <-ch
	p.n = 1
}

//lean:system
func NobodySendsDeadlock() {
	ch := make(chan *node)
	p := <-ch
	p.n = 1
}

// Each iteration has its own pointer.
//
//lean:system
func LoopOK() {
	ch := make(chan *node, 2)
	a := &node{}
	ch <- a
	ch <- &node{}
	close(ch)
	done := make(chan int)
	for p := range ch {
		go func() {
			p.n = 1
			done <- 1
		}()
	}
	<-done
	<-done
	want(a.n == 1)
}

// The lock 0 is the one of other, and not of the nil pointer.
//
//lean:system
func RangeNilLockPanic() {
	ch := make(chan *node, 1)
	other := &node{}
	other.mu.Lock()
	ch <- nil
	for p := range ch {
		p.mu.Lock()
	}
}
