// Package input has ranges over a map with no model in a concurrent program.
package input

import "sync"

type box struct{ m map[int]int }

type node struct {
	mu sync.Mutex
	n  int
}

// Each of these can add an entry, or changes one that did not come yet.
//
//lean:system
func Adds() {
	m := map[int]int{1: 1}
	for k := range m {
		m[k+1] = 1
	}
	for k := range m {
		k = 2
		m[k] = 1
	}
	for k := range m {
		delete(m, k)
		m[k] = 1
	}
	for range m {
		m[1]++
	}
	for a := range m {
		for b := range m {
			m[b] = a
		}
	}
	for k := range m {
		{
			k := k + 1
			m[k] = 1
		}
	}
	for range m {
		m = map[int]int{2: 2}
	}
	b := box{m: map[int]int{1: 1}}
	for k := range b.m {
		delete(b.m, k)
	}
	for range b.m {
		b = box{}
	}
	mm := map[int]map[int]int{1: {1: 1}}
	i := 1
	for range mm[i] {
		i = 2
	}
}

//lean:system
func Forms() {
	m := map[int]int{1: 1}
	var k, v int
	for k, v = range m {
	}
	for k = range m {
	}
	_, _ = k, v
	for _, xs := range map[int][]int{1: {1}} {
		_ = xs
	}
	for _, p := range map[int]*node{} {
		p.n = 1
	}
}

//lean:system
func Shared() {
	m := map[int]int{1: 1}
	done := make(chan int)
	go func() {
		m[2] = 2
		done <- 1
	}()
	for k := range m {
		_ = k
	}
	<-done
}

func change(m map[int]int) {
	for k := range m {
		delete(m, k)
	}
}

//lean:system
func Parameter() {
	m := map[int]int{1: 1}
	change(m)
}

// Accepted: these are not in the errors.
//
//lean:system
func Accepted() {
	m := map[int]int{1: 1}
	for k, v := range m {
		if v == 1 {
			delete(m, k)
		}
	}
	for k := range m {
		m[k]++
	}
	b := box{m: map[int]int{1: 1}}
	for k := range b.m {
		m[k] = 1
	}
	for k := range m {
		delete(m, k)
		b.m[k] = 1
	}
	n := map[int]int{}
	for k := range m {
		delete(m, k)
		n[k] = 1
	}
}
