// Package goparam has functions that the program only starts with go, and whose
// function literals use a parameter that is or has a map or a slice (#928).
package goparam

import "sync"

type node struct {
	mu sync.Mutex
	n  int
}

type graph struct {
	name  string
	nodes map[string]*node
	kids  map[string][]string
	size  int
}

type pair struct{ a, b int }

func want(ok bool) {
	if !ok {
		panic("want")
	}
}

func reader(g graph, done chan int) {
	go func() {
		p := g.nodes["a"]
		p.mu.Lock()
		p.n++
		p.mu.Unlock()
		want(g.size == 2 && g.name == "g" && len(g.nodes) == 2)
		done <- 1
	}()
	p := g.nodes["a"]
	p.mu.Lock()
	p.n++
	p.mu.Unlock()
	done <- 1
}

//lean:system
func StructOK() {
	a := &node{n: 1}
	g := graph{name: "g", size: 2, nodes: map[string]*node{"a": a, "b": {}}}
	done := make(chan int)
	go reader(g, done)
	<-done
	<-done
	want(a.n == 3 && g.nodes["a"] == a)
}

//lean:system
func TwoStartsOK() {
	a := &node{}
	g := graph{name: "g", size: 2, nodes: map[string]*node{"a": a, "b": {}}}
	done := make(chan int)
	go reader(g, done)
	go reader(g, done)
	for i := 0; i < 4; i++ {
		<-done
	}
	want(a.n == 4)
}

func unlocked(g graph, done chan int) {
	go func() {
		p := g.nodes["a"]
		p.n = 1
		done <- 1
	}()
}

//lean:system
func NodeRace() {
	a := &node{}
	g := graph{nodes: map[string]*node{"a": a}}
	done := make(chan int)
	go unlocked(g, done)
	a.n = 2
	<-done
}

//lean:system
func NilNodePanic() {
	done := make(chan int)
	go unlocked(graph{nodes: map[string]*node{}}, done)
	<-done
}

func maps(m map[string]int, xs []int, done chan int) {
	go func() {
		sum := 0
		for _, x := range xs {
			sum += x
		}
		done <- m["a"] + sum
	}()
}

//lean:system
func MapOK() {
	m := map[string]int{"a": 1}
	xs := []int{2, 3}
	done := make(chan int)
	go maps(m, xs, done)
	want(m["a"] == 1 && xs[1] == 3)
	v := <-done
	want(v == 6)
}

//lean:system
func FreshOK() {
	done := make(chan int)
	go maps(map[string]int{"a": 5}, nil, done)
	v := <-done
	want(v == 5)
}

func (p *node) start(g graph, done chan int) {
	go func() {
		p.mu.Lock()
		p.n += g.size
		p.mu.Unlock()
		done <- 1
	}()
}

//lean:system
func MethodOK() {
	p := &node{}
	done := make(chan int)
	go p.start(graph{size: 7}, done)
	<-done
	want(p.n == 7)
}

func plain(v pair, done chan int) {
	go func() { done <- v.a + v.b }()
}

// A struct with no map: the caller has no part of it, so a plain call is fine.
//
//lean:system
func PlainCallOK() {
	x := pair{1, 2}
	done := make(chan int)
	plain(x, done)
	x.a = 10
	v := <-done
	want(v == 3)
}

func nested(g graph, done chan int) {
	go func() {
		go func() { done <- g.size }()
	}()
}

//lean:system
func NestedOK() {
	done := make(chan int)
	go nested(graph{size: 4}, done)
	v := <-done
	want(v == 4)
}

func forever(g graph, done chan int) {
	go func() { done <- g.size }()
}

//lean:system
func NobodyReceivesDeadlock() {
	done := make(chan int)
	go forever(graph{size: 1}, done)
	<-done
	<-done
}

func named(g graph, done chan int) {
	bump := func() {
		p := g.nodes["a"]
		p.mu.Lock()
		p.n += g.size
		p.mu.Unlock()
	}
	bump()
	bump()
	done <- 1
}

// A named literal (#1474) uses the parameter.
//
//lean:system
func NamedOK() {
	a := &node{}
	done := make(chan int)
	go named(graph{size: 3, nodes: map[string]*node{"a": a}}, done)
	<-done
	want(a.n == 6)
}

func namedUnlocked(g graph, done chan int) {
	set := func() {
		p := g.nodes["a"]
		p.n = 1
	}
	set()
	done <- 1
}

//lean:system
func NamedRace() {
	a := &node{}
	done := make(chan int)
	go namedUnlocked(graph{nodes: map[string]*node{"a": a}}, done)
	a.n = 2
	<-done
}
