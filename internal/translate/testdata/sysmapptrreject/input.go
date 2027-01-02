package sysmapptrreject

import (
	"fmt"
	"sync"
	"sync/atomic"
)

type node struct {
	mu   sync.Mutex
	n    int
	xs   []int
	hits atomic.Int64
	next *node
}

type locked struct{ mu sync.Mutex }

func use(xs []int) {}

// The slice of a node is shared memory, also through a map that only one
// goroutine has.
//
//lean:system
func SharedSlice() {
	m := map[string]*node{"a": {xs: []int{1}}}
	for _, x := range m["a"].xs {
		_ = x
	}
	xs := m["a"].xs
	use(m["a"].xs)
	_ = xs
}

func give(m map[string]*node) []int {
	return m["a"].xs
}

//lean:system
func Return() {
	_ = give(map[string]*node{"a": {}})
}

// Go does not say if the nil pointer panics before the receive.
//
//lean:system
func Order() {
	m := map[string]*node{}
	ch := make(chan int64)
	m["a"].hits.Add(<-ch)
}

// No field shows if the pointer is nil.
//
//lean:system
func NoCell() {
	m := map[string]*locked{"a": {}}
	m["b"].mu.Lock()
}

//lean:system
func Values() {
	m := map[string]*node{"a": {}}
	fmt.Println(m["a"])
	c := *m["a"]
	p := m["a"].next
	m["a"], m["b"] = m["b"], m["a"]
	switch m["a"] {
	case p:
	}
	var x any = m["a"]
	_, _ = c.n, x
}

func set(m map[string]*node) { m["a"] = nil }

//lean:system
func Param() {
	set(map[string]*node{})
}

// The pointer of the condition can be nil.
//
//lean:system
//lean:always p.n >= 0
func Always() {
	m := map[string]*node{"a": {}}
	p := m["a"]
	p.n = 1
}

//lean:system
func Slices() {
	ps := []*node{{}}
	ps[0].n = 1
	ch := make(chan *node)
	ch <- ps[0]
}
