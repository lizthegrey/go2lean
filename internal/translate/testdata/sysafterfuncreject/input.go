// Package sysafterfuncreject has the uses of a *time.Timer that a concurrent
// program has no model for.
package sysafterfuncreject

import "time"

type counter struct{ n int }

func (c *counter) inc() { c.n++ }

func (c *counter) next() time.Duration {
	c.n++
	return 1
}

func tick() {}

//lean:system
func Results() {
	t := time.AfterFunc(0, func() {})
	if t.Stop() {
		tick()
	}
	ok := t.Reset(1)
	_ = ok
	_ = t.Stop()
}

//lean:system
func Functions() {
	c := &counter{}
	time.AfterFunc(0, tick)
	time.AfterFunc(0, c.inc)
	time.AfterFunc(0, nil)
	f := func() {}
	time.AfterFunc(0, f)
	go time.AfterFunc(0, func() {})
	defer time.AfterFunc(0, func() {})
	g := time.AfterFunc
	g(0, func() {})
}

//lean:system
func Timers() {
	t := time.NewTimer(1)
	t.Stop()
	u := &time.Timer{}
	u.Stop()
	v := new(time.Timer)
	v.Stop()
	var w time.Timer
	w.Stop()
	x := time.AfterFunc(0, func() {})
	<-x.C
	y := *x
	y.Stop()
	h := x.Stop
	h()
	go x.Stop()
	(*time.Timer).Stop(x)
	var i any = x
	_ = i
	p := &x
	(*p).Stop()
}

type box struct {
	t *time.Timer
	n int
}

func (b *box) swap() time.Duration {
	b.t = nil
	return 1
}

//lean:system
func Order() {
	c := &counter{}
	x, y := c.n, time.AfterFunc(0, func() { c.n++ })
	_, _ = x, y
	b := &box{t: y}
	b.t.Reset(b.swap())
}

//lean:system
func Loop() {
	xs := []int{1}
	time.AfterFunc(0, func() { xs[0]++ })
	for range 2 {
		t := time.AfterFunc(0, func() {})
		defer t.Stop()
	}
}
