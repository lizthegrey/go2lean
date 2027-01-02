package sysmapptr

import "sync"

type node struct {
	mu sync.Mutex
	n  int
}

func (p *node) inc() {
	p.mu.Lock()
	defer p.mu.Unlock()
	p.n++
}

//lean:system
func Lookup() {
	m := map[string]*node{"a": {n: 1}}
	p, ok := m["a"]
	if ok && p != nil {
		p.inc()
	}
	m["b"] = p
	m["b"].inc()
}
