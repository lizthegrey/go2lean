// Package sysvaluerecv has methods with a value receiver in concurrent programs.
package sysvaluerecv

type probe struct {
	tcp    *probe
	period int
}

func (p probe) get() int { return p.period }

type pair struct{ a, b int }

func (p pair) sum(n int) int { return p.a + p.b + n }

func (p *pair) inc() { p.a++ }

func (p pair) next() int {
	p.inc()
	return p.a
}

//lean:system
func Calls() {
	p := &probe{period: 1}
	q := pair{1, 2}
	s := &pair{3, 4}
	done := make(chan int)
	go func() {
		n := p.get()
		done <- s.sum(n)
	}()
	a := p.get()
	b := q.sum(1)
	c := q.next()
	d := s.next()
	go q.sum(2)
	<-done
	_, _, _, _ = a, b, c, d
}
