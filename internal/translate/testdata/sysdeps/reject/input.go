// Package reject has the calls that stay errors.
package reject

import "example.com/sysdeps/lib"

//lean:system
func Vars() {
	lib.SetTotal(1)
	n := lib.Total()
	_ = n
	s := lib.Name()
	_ = s
}

//lean:system
func Loops() {
	n := lib.Loop(3)
	_ = n
}

//lean:system
func Value() {
	p := lib.Probe{Period: 1}
	n := p.Get()
	_ = n
	f := lib.Total
	_ = f
}

//lean:system
func Deferred() {
	defer lib.SetTotal(1)
}

//lean:system
func Generic() {
	n := lib.Next(int8(127))
	_ = n
}

//lean:system
func Promoted() {
	o := &lib.Outer{}
	o.Inc()
}

//lean:system
func Pointers() {
	n := 0
	lib.Store(&n)
	lib.Variadic(1, 2)
}

//lean:system
func OldLoop() {
	ch := make(chan int, 2)
	lib.Each(ch)
}

//lean:system
func Server() {
	lib.Serve()
}

//lean:system
func Overlap() {
	n := 1
	lib.Move(&n, &n)
}

//lean:system
func OverlapInside() {
	lib.Twice()
}
