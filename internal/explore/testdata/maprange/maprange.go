// Package maprange has a range over a map in concurrent programs.
package maprange

import "sync"

func three() map[int]int { return map[int]int{1: 10, 2: 20, 3: 30} }

// Each entry comes once.
//
//lean:system
func SumOK() {
	m := three()
	keys, sum := 0, 0
	for k, v := range m {
		keys += k
		sum += v
	}
	if keys != 6 || sum != 60 || len(m) != 3 {
		panic("sum")
	}
}

// The first key is not always the first one of the literal.
//
//lean:system
func OrderPanic() {
	last := 0
	for k := range three() {
		if k < last {
			panic("the order is not fixed")
		}
		last = k
	}
}

// Any entry can be the last one.
//
//lean:system
func LastPanic() {
	last := 0
	for k := range three() {
		last = k
	}
	if last == 2 {
		panic("2 is the last")
	}
}

// A deleted entry does not come: 1 deletes 2, and 2 deletes 1.
//
//lean:system
func DeleteOK() {
	m := map[int]int{1: 2, 2: 1}
	n := 0
	for k, v := range m {
		delete(m, v)
		n++
		if m[k] != v {
			panic("the entry is there")
		}
	}
	if n != 1 || len(m) != 1 {
		panic("count")
	}
}

// The loop deletes its own entry.
//
//lean:system
func DrainOK() {
	m := three()
	for k := range m {
		delete(m, k)
	}
	if len(m) != 0 {
		panic("not empty")
	}
}

// An assignment to the entry of the loop.
//
//lean:system
func SetOK() {
	m := three()
	for k := range m {
		m[k] += k
		m[k]++
	}
	if m[1] != 12 || m[2] != 23 || m[3] != 34 {
		panic("set")
	}
}

// continue goes to the next entry, and break ends the loop.
//
//lean:system
func ControlOK() {
	n, seen := 0, 0
	for k := range three() {
		if k == 2 {
			continue
		}
		n += k
	}
	for range three() {
		seen++
		if seen == 2 {
			break
		}
	}
	if n != 4 || seen != 2 {
		panic("control")
	}
}

// Nothing comes from a nil map or an empty one.
//
//lean:system
func EmptyOK() {
	var m map[int]int
	for range m {
		panic("nil")
	}
	for range map[int]int{} {
		panic("empty")
	}
}

// A loop in a loop over the same map.
//
//lean:system
func NestedOK() {
	m := map[int]int{1: 1, 2: 2}
	n := 0
	for a := range m {
		for b := range m {
			n += a * b
		}
	}
	if n != 9 {
		panic("nested")
	}
}

// The loop assigns its key, which is a new variable in each iteration.
//
//lean:system
func AssignedKeyOK() {
	m := three()
	n := 0
	for k, v := range m {
		k = v
		v = 0
		n += k + v
	}
	if n != 60 {
		panic("key")
	}
}

type point struct{ x, y int }

// Keys that are strings, and values that are structs.
//
//lean:system
func ValuesOK() {
	n := 0
	for k, v := range map[string]point{"a": point{1, 2}, "b": point{3, 4}} {
		if k == "a" && v.y != 2 || k == "b" && v.y != 4 {
			panic("value")
		}
		n += v.x
	}
	if n != 4 {
		panic("values")
	}
}

// A goroutine for each entry.
//
//lean:system
func WorkersOK() {
	var wg sync.WaitGroup
	var mu sync.Mutex
	total := 0
	for k := range map[int]bool{1: true, 2: true} {
		wg.Add(1)
		go func() {
			defer wg.Done()
			mu.Lock()
			total += k
			mu.Unlock()
		}()
	}
	wg.Wait()
	if total != 3 {
		panic("total")
	}
}

func both(a, b chan int, wg *sync.WaitGroup) {
	defer wg.Done()
	for k := range map[int]bool{0: true, 1: true} {
		if k == 0 {
			a <- 1
		} else {
			b <- 1
		}
	}
	<-a
	<-b
}

// Two goroutines take two locks in the order of a map.
//
//lean:system
func LockOrderDeadlock() {
	a, b := make(chan int, 1), make(chan int, 1)
	var wg sync.WaitGroup
	wg.Add(2)
	go both(a, b, &wg)
	go both(a, b, &wg)
	wg.Wait()
}

// A send for each entry, with room for one.
//
//lean:system
func SendDeadlock() {
	ch := make(chan int, 1)
	for k := range map[int]bool{1: true, 2: true} {
		ch <- k
	}
}
