// Package otherpkg has concurrent programs that call the functions of another
// package of the module (#928). The end of a name is what the program does.
package otherpkg

import (
	"github.com/kitproj/go2lean/internal/diff/testdata/otherpkg/lib"
	"github.com/kitproj/go2lean/internal/diff/testdata/otherpkg/lib/deep"
)

// Start has the name of a function of lib and of deep.
func Start(ch chan int) { ch <- 2 }

// KindOK reads the fields of a struct of lib in two goroutines.
//
//lean:system
func KindOK() {
	t := &lib.Task{Ports: []int{1}}
	done := make(chan string)
	go func() { done <- t.Policy() }()
	service := t.GetKind() == lib.Service
	policy := <-done
	always := policy == "Always"
	t.Kind = lib.Job
	never := t.Policy() == "Never"
	_, _, _ = service, always, never
}

//lean:system
func LockOK() {
	b := &lib.Box{}
	done := make(chan int)
	go func() {
		b.Add(1)
		done <- 0
	}()
	b.Add(2)
	<-done
	n := b.Add(0)
	_ = n
}

// OrderOK can end with each of the two values of n.
//
//lean:system
func OrderOK() {
	b := &lib.Box{}
	done := make(chan int)
	go func() {
		b.Add(1)
		done <- 0
	}()
	n := b.Add(2)
	<-done
	_ = n
}

//lean:system
func CallRace() {
	t := &lib.Task{}
	done := make(chan int)
	go func() {
		t.Ran()
		done <- 0
	}()
	t.Ran()
	<-done
}

//lean:system
func ReadRace() {
	t := &lib.Task{}
	done := make(chan int)
	go func() {
		t.Ran()
		done <- 0
	}()
	n := t.Runs()
	<-done
	_ = n
}

//lean:system
func LeakDeadlock() {
	b := &lib.Box{}
	b.Leak(1)
	b.Leak(-1)
	b.Add(1)
}

//lean:system
func TwoDeadlock() {
	a := &lib.Box{}
	b := &lib.Box{}
	done := make(chan int)
	go func() {
		lib.Both(a, b)
		done <- 0
	}()
	lib.Both(b, a)
	<-done
}

//lean:system
func CheckPanic() {
	b := &lib.Box{}
	lib.Check(b.Add(2))
	lib.Check(b.Add(1))
}

// NamesOK calls three functions with one name, and methods of two types with one name.
//
//lean:system
func NamesOK() {
	ch := make(chan int)
	lib.Start(ch)
	go Start(ch)
	x := <-ch
	y := <-ch
	z := <-ch
	sum := x + y + z
	b := &lib.Box{}
	d := &deep.Box{}
	m, n := b.Add(1), d.Add(1)
	all := lib.Deep()
	_, _, _, _ = sum, m, n, all
}

// OpenOK: one of the two goroutines opens the box.
//
//lean:system
func OpenOK() {
	b := &lib.Box{}
	done := make(chan bool)
	go func() { done <- b.Open() }()
	mine := b.Open()
	other := <-done
	_, _ = mine, other
}

//lean:system
func TimerOK() {
	ch := make(chan int, 1)
	t := lib.After(ch)
	n := <-ch
	t.Stop()
	_ = n
}

//lean:system
func SliceOK() {
	xs := []int{1, 2, 3}
	sum := lib.Sum(xs)
	xs[0] = 5
	sum2 := lib.Sum(xs)
	_, _ = sum, sum2
}

// StructOK writes the fields of a struct of another package here.
//
//lean:system
func StructOK() {
	d := &deep.Box{}
	done := make(chan int)
	go func() {
		d.N = 4
		done <- 0
	}()
	<-done
	n := d.Add(1)
	_ = n
}
