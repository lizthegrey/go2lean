// Package use has concurrent programs that call the functions of another package.
package use

import "example.com/sysdeps/lib"

//lean:system
func Kinds() {
	t := &lib.Task{Ports: []int{1}}
	done := make(chan string)
	go func() { done <- t.Policy() }()
	policy := <-done
	if kind := t.GetKind(); policy != "Always" || kind != lib.Service {
		panic("the kind is wrong")
	}
}

//lean:system
func Count() {
	c := &lib.Counter{}
	done := make(chan int)
	go func() {
		c.Add(1)
		done <- 0
	}()
	c.Add(2)
	<-done
	if n := c.Add(0); n != 3 {
		panic("the sum is wrong")
	}
}

//lean:system
func Started() {
	ch := make(chan int)
	lib.Send(ch, 4)
	if v := <-ch; v != 11 {
		panic("the value is wrong")
	}
}

//lean:system
func Move() {
	n, m := 0, 1
	lib.Move(&n, &m)
	lib.Wait(0)
	if n != 1 || m != 0 {
		panic("the values are wrong")
	}
}
