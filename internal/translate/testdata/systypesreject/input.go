// Package systypesreject has variables of types that a concurrent program has
// no model for: the model would keep a number and lose the rest (issue #1129).
package systypesreject

import (
	"sync"
	"sync/atomic"
)

type box struct{ v any }

func named(a any, _ any, f float64) (r error) { return }

// A return with no values gives a result that is _ too.
func blank() (_ any, ok bool) { return }

//lean:system
func Types() {
	var a any = 5
	var b any = int64(5)
	if a != b {
		panic("differ")
	}
	var f float64
	f++
	var p *string
	ch := make(chan any, 1)
	v := <-ch
	var s []float32
	var x box
	var fn func(int)
	var once sync.Once
	go func(e error) { _ = e }(nil)
	_, _, _, _, _, _ = p, v, s, x, fn, &once
	_, _ = blank()
	err := named(nil, nil, 1)
	if err != nil {
		panic("err")
	}
}

func store(q *atomic.Int64, r *int) {
	q.Store(2)
	*r = 2
}

// These have a model.
//
//lean:system
func Good() {
	n := 0
	p := &n
	*p = 1
	var i atomic.Int64
	store(&i, p)
	wg, mu, rw := &sync.WaitGroup{}, &sync.Mutex{}, &sync.RWMutex{}
	wg.Wait()
	mu.Lock()
	rw.Lock()
	var e struct{}
	_ = e
}
