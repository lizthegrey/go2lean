// Package mapptr has maps of pointers to structs in concurrent programs: the
// pointer keeps its identity, a missing entry is nil, and a use of nil panics
// where Go panics (#928).
package mapptr

import (
	"maps"
	"sync"
	"sync/atomic"
)

type node struct {
	mu    sync.Mutex
	n     int
	ready chan int
	hits  atomic.Int64
	total int64
	in    inner
}

type inner struct {
	mu   sync.RWMutex
	kids map[string]*node
	k    int
}

func (n *node) set(v int) {
	n.mu.Lock()
	n.n = v
	n.mu.Unlock()
}

func (n *node) get() int {
	n.mu.Lock()
	defer n.mu.Unlock()
	return n.n
}

func (n *node) isNil() bool { return n == nil }

func (i *inner) bump() { i.k++ }

func want(ok bool) {
	if !ok {
		panic("want")
	}
}

//lean:system
func IdentityOK() {
	a := &node{n: 1}
	m := map[string]*node{"a": a, "b": {n: 2}, "none": nil}
	p := m["a"]
	p.n = 5
	want(a.n == 5 && p == a && m["a"] == a && m["b"] != a)
	m["c"] = m["b"]
	m["c"].n++
	want(m["b"].n == 3 && m["b"] == m["c"])
	q, ok := m["b"]
	want(ok && q.n == 3)
	q, ok = m["x"]
	want(!ok && q == nil && q.isNil())
	q, ok = m["none"]
	want(ok && q == nil && nil == m["none"])
	_, ok = m["none"]
	want(ok && m["y"] == nil && len(m) == 4)
	m["b"] = a
	m["c"].set(9)
	want(m["b"].get() == 5 && m["c"].get() == 9)
	delete(m, "b")
	want(m["b"] == nil && a != nil && m["c"].in.k == 0)
	m["a"].in.bump()
	m["a"].in.k += 2
	m["a"].hits.Add(3)
	want(a.in.k == 3 && a.hits.Load() == 3)
	m["new"] = new(node)
	want(m["new"].n == 0 && m["new"] != a)
}

//lean:system
func NestedOK() {
	root := &node{}
	root.in.kids = map[string]*node{}
	kid := &node{n: 4}
	root.in.kids["k"] = kid
	m := map[int]*node{0: root}
	p := m[0]
	want(p.in.kids["k"] == kid && p.in.kids["none"] == nil)
	p.in.kids["k"].n++
	want(kid.n == 5)
}

//lean:system
func RangeOK() {
	a, b := 1, 2
	m := map[int]*node{a: {n: 10}, b: {n: 20}}
	sum := 0
	for k, p := range m {
		p.n += k
		sum += p.n
	}
	want(sum == 33 && m[1].n == 11 && m[2].n == 22)
}

func work(p *node, wg *sync.WaitGroup) {
	defer wg.Done()
	p.set(p.get() + 1)
}

//lean:system
func WorkersOK() {
	var wg sync.WaitGroup
	m := map[string]*node{"a": {}, "b": {n: 7}}
	wg.Add(2)
	go work(m["a"], &wg)
	go work(m["b"], &wg)
	wg.Wait()
	want(m["a"].n == 1 && m["b"].n == 8)
}

//lean:system
func AliasRace() {
	m := map[string]*node{"a": {}}
	m["b"] = m["a"]
	done := make(chan int)
	go func(p *node) {
		p.n = 1
		done <- 1
	}(m["a"])
	m["b"].n = 2
	<-done
}

//lean:system
func DeferOK() {
	m := map[string]*node{"a": {}}
	func2(m["a"])
	want(m["a"].get() == 1)
}

func func2(p *node) {
	p.in.mu.RLock()
	defer p.in.mu.RUnlock()
	defer p.hits.Add(1)
	p.n++
}

//lean:system
func ReadPanic() {
	m := map[string]*node{}
	want(m["a"].n == 0)
}

//lean:system
func WritePanic() {
	m := map[string]*node{}
	m["a"].n = 1
}

// The lock 0 is the one of the node in the map, and not of the nil pointer.
//
//lean:system
func LockPanic() {
	m := map[string]*node{"a": {}}
	m["b"].mu.Lock()
}

//lean:system
func MethodPanic() {
	m := map[string]*node{"a": {}}
	m["b"].set(1)
}

//lean:system
func EmbeddedAddressPanic() {
	m := map[string]*node{"a": {}}
	p := m["b"]
	i := &p.in
	_ = i
}

//lean:system
func AddressPanic() {
	m := map[string]*node{"a": {}}
	p := m["b"]
	i := &p.n
	_ = i
}

//lean:system
func AtomicPanic() {
	m := map[string]*node{"a": {}}
	m["b"].hits.Add(1)
}

func deferNil(p *node) {
	defer p.mu.Unlock()
	select {}
}

// Go panics at the defer, before the select waits.
//
//lean:system
func DeferNilPanic() {
	m := map[string]*node{"a": {}}
	deferNil(m["b"])
}

//lean:system
func RangeNilPanic() {
	for _, p := range map[int]*node{1: nil} {
		p.n = 1
	}
}

// Go receives before it goes through the pointer of an assignment.
//
//lean:system
func AssignOrderDeadlock() {
	m := map[string]*node{}
	ch := make(chan int)
	m["a"].n = <-ch
}

//lean:system
func NilMapPanic() {
	var m map[string]*node
	want(m["a"] == nil)
	m["a"] = &node{}
}

// graph has a map of nodes behind a lock, as the scheduler of Kit does.
type graph struct {
	mu    sync.Mutex
	nodes map[string]*node
}

func (g *graph) add(name string, p *node) {
	g.mu.Lock()
	g.nodes[name] = p
	g.mu.Unlock()
}

func (g *graph) hit(name string) bool {
	g.mu.Lock()
	defer g.mu.Unlock()
	p, ok := g.nodes[name]
	if ok && p != nil {
		p.n++
		g.nodes[name].in.k++
	}
	return ok
}

//lean:system
func GraphOK() {
	g := &graph{nodes: map[string]*node{}}
	a := &node{}
	g.add("a", a)
	g.add("b", a)
	done := make(chan bool)
	go func() { done <- g.hit("a") }()
	want(g.hit("b") && !g.hit("c"))
	ok := <-done
	want(ok)
	want(a.n == 2 && a.in.k == 2)
}

//lean:system
func UnlockedMapRace() {
	g := &graph{nodes: map[string]*node{"a": {}}}
	done := make(chan int)
	go func() {
		g.nodes["b"] = nil
		done <- 1
	}()
	g.nodes["a"].n = 1
	<-done
}

func total(m map[string]*node) int {
	m["a"].n++ // the caller sees it: the pointer is the same
	return m["a"].n + m["b"].n
}

//lean:system
func ParamOK() {
	m := map[string]*node{"a": {n: 1}, "b": {n: 2}}
	want(total(m) == 4 && m["a"].n == 2)
	c := maps.Clone(m)
	c["a"].n = 7
	c["b"] = nil
	want(m["a"].n == 7 && m["b"] != nil && c["b"] == nil)
}

//lean:system
func SendOK() {
	a := &node{}
	ch := make(chan map[string]*node)
	go func() {
		m := <-ch
		m["a"].n = 3
		m["a"].ready <- 1
	}()
	a.ready = make(chan int)
	ch <- map[string]*node{"a": a}
	<-a.ready
	want(a.n == 3)
}

//lean:system
func LoopOK() {
	m := map[int]*node{}
	for i := range 3 {
		m[i] = &node{n: i}
	}
	for i := 0; i < 3; i++ {
		p := m[i]
		p.n *= 2
	}
	i := 0
	i, m[i].n = 2, 9
	want(i == 2 && m[0].n == 9 && m[1].n == 2 && m[2].n == 4)
	p := m[1]
	p = m[p.n]
	want(p == m[2])
}

// Two goroutines of the loop write the one node.
//
//lean:system
func LoopRace() {
	a := &node{}
	var wg sync.WaitGroup
	for _, p := range map[int]*node{1: a, 2: a} {
		wg.Add(1)
		go func() {
			defer wg.Done()
			p.n++
		}()
	}
	wg.Wait()
}

//lean:system
func NestedLockPanic() {
	m := map[string]*node{"a": {}}
	m["b"].in.mu.RLock()
}

//lean:system
func NestedReceiverPanic() {
	m := map[string]*node{}
	touch(&m["b"].in)
}

func touch(*inner) {}

func deferAtomic(p *node) {
	defer p.hits.Add(1)
	select {}
}

//lean:system
func DeferAtomicPanic() {
	m := map[string]*node{}
	deferAtomic(m["b"])
}

// next gives 0, 1, 2, … : Go calls it once for each m[next(&i)].
func next(i *int) int {
	*i++
	return *i - 1
}

func lockAt(m map[int]*node, i *int) {
	m[0].mu.Lock()
	defer m[next(i)].mu.Unlock()
	m[0].n++
}

//lean:system
func KeyOnceDeferOK() {
	m := map[int]*node{0: {}}
	i := 0
	lockAt(m, &i)
	want(i == 1)
}

func lockAddress(mu *sync.Mutex) { mu.Lock() }

//lean:system
func KeyOnceAddressOK() {
	m := map[int]*node{0: {}, 1: {}, 2: {}, 3: {}, 4: {}, 5: {}, 6: {}}
	i := 0
	lockAddress(&m[next(&i)].mu)
	want(i == 1)
	m[next(&i)].mu.Lock()
	want(i == 2)
	touch(&m[next(&i)].in)
	want(i == 3)
	m[next(&i)].in.bump()
	want(i == 4)
	_ = &m[next(&i)].mu
	want(i == 5)
	q := &m[next(&i)].in
	want(i == 6 && q.k == 0)
	eq := m[next(&i)] == nil
	want(i == 7 && !eq)
}

func deferForms(m map[int]*node, i *int) {
	defer m[next(i)].in.mu.RUnlock()
	defer atomic.AddInt64(&m[next(i)].total, 1)
	defer close(m[next(i)].ready)
	m[0].in.mu.RLock()
}

//lean:system
func KeyOnceDefersOK() {
	m := map[int]*node{0: {}, 1: {}, 2: {ready: make(chan int)}}
	i := 0
	deferForms(m, &i)
	want(i == 3 && m[1].total == 1)
	<-m[2].ready
}

// The second value of next is no key, so a second call of it would hide or
// make a panic.
//
//lean:system
func KeyOncePanic() {
	m := map[int]*node{1: {}}
	i := 0
	m[next(&i)].mu.Lock()
}

// The two keys have one node, so the unlock is right with each of them, and
// only the panic shows how many calls of the key there are (issue #1599).
//
//lean:system
func KeyOnceAliasPanic() {
	i := 0
	p := &node{}
	m := map[int]*node{0: p, 1: p}
	m[0].mu.Lock()
	defer m[next(&i)].mu.Unlock()
	if i == 1 {
		panic(1)
	}
}

func deferMissing(m map[int]*node, i *int) {
	defer m[next(i)].mu.Unlock()
	select {}
}

// The entry 0 is missing: Go panics at the defer, also if the entry 1 is there.
//
//lean:system
func KeyOnceNilPanic() {
	i := 0
	deferMissing(map[int]*node{1: {}}, &i)
}

type base struct{ k int }

func (*base) nothing() {}

type derived struct {
	n int
	base
}

// Go goes through the nil pointer to get the embedded struct.
//
//lean:system
func PromotedPanic() {
	m := map[int]*derived{}
	m[1].nothing()
}
