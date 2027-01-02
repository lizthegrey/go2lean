// Package oncereject defers calls of package sync that have no model as a deferred call (issue
// #1952), and uses a sync.Once where go2lean does not know which memory it makes new (issue #1937).
package oncereject

import "sync"

type C struct {
	once sync.Once
	n    int
}

func Field(c *C) { defer c.once.Do(func() { panic("x") }) }

func Local() {
	var o sync.Once
	defer o.Do(func() { panic("x") })
}

func Nested(c *C) {
	if c.n > 0 {
		defer c.once.Do(func() {})
	}
}

func Store() {
	var m sync.Map
	defer m.Store("a", 1)
}

func Delete() {
	var m sync.Map
	defer m.Delete("a")
}

// Read needs the count before Do, and the model has it after.
func Read(c *C, f func(int) func()) { c.once.Do(f(c.n)) }

func Slice(o []sync.Once, c *C) int {
	o[0].Do(func() {})
	return c.n
}

func Unlock(mu *sync.Mutex) {
	mu.Lock()
	defer mu.Unlock()
}
