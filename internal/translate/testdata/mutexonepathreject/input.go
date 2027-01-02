// Package mutexonepathreject has misuses of a mutex on one path of a function,
// or of a mutex that has no name of its own (issue #972). Go ends each function
// with a fatal error or a deadlock for some arguments, but for the ones that
// say so: go2lean cannot follow the mutex in those.
package mutexonepathreject

import (
	"log"
	"sync"
)

var (
	mu sync.Mutex
	rw sync.RWMutex
)

type S struct {
	mu sync.Mutex
	n  int
}

type P struct {
	s *S
	n int
}

func UnlockInIf(a bool) int {
	mu.Lock()
	if a {
		mu.Unlock()
	}
	defer mu.Unlock()
	return 1
}

func UnlockInIfAfterDefer(a bool) int {
	mu.Lock()
	defer mu.Unlock()
	if a {
		mu.Unlock()
	}
	return 1
}

func LockInIf(a bool) int {
	if a {
		mu.Lock()
	}
	defer mu.Unlock()
	return 1
}

func LockInIfUnlock(a bool) {
	if a {
		mu.Lock()
	}
	mu.Unlock()
}

func UnlockThenLock(a bool) {
	if a {
		mu.Unlock()
	}
	mu.Lock()
}

func ReadUnlockInIf(a bool) int {
	rw.RLock()
	if a {
		defer rw.RUnlock()
	}
	rw.RUnlock()
	return 1
}

func TwoSwitches(a, b int) int {
	mu.Lock()
	switch {
	case a == 1:
		defer mu.Unlock()
	}
	switch {
	case b == 1:
		mu.Unlock()
	}
	return 1
}

// Right in Go: go2lean does not compare the two conditions.
func SameCondition(a bool) int {
	if a {
		mu.Lock()
	}
	if a {
		mu.Unlock()
	}
	return 1
}

func ReadUnlockTwice() {
	rw.RLock()
	rw.RUnlock()
	rw.RUnlock()
}

func ReadUnlockDeferTwice() int {
	rw.RLock()
	defer rw.RUnlock()
	defer rw.RUnlock()
	return 1
}

func UnlockInLoop(n int) {
	mu.Lock()
	for range n {
		mu.Unlock()
	}
}

func LockInLoop(n int) {
	for range n {
		mu.Lock()
	}
}

func Break(n int) {
	mu.Lock()
	for i := range n {
		if i == 3 {
			mu.Unlock()
			break
		}
	}
	mu.Unlock()
}

func Continue(n int) {
	for i := range n {
		mu.Lock()
		if i == 3 {
			continue
		}
		mu.Unlock()
	}
}

func Post(n int) {
	//lean:decreases n - i
	for i := 0; i < n; i++ {
		mu.Lock()
	}
}

func PostIndex(xs []S) {
	//lean:decreases len(xs) - i
	for i := 0; i < len(xs); i++ {
		xs[i].mu.Lock()
	}
}

// Right in Go: the break of the outer loop is a variable and a condition in the
// model, and go2lean does not compare conditions.
func BreakOuter(n int) {
	mu.Lock()
outer:
	for range n {
		for i := range n {
			if i == 2 {
				mu.Unlock()
				break outer
			}
		}
	}
}

func BreakSwitch(a, b int) {
	mu.Lock()
	switch a {
	case 1:
		if b == 1 {
			break
		}
		mu.Unlock()
	default:
		mu.Unlock()
	}
	mu.Lock()
}

func Goto(a int) {
	mu.Lock()
	if a > 0 {
		goto done
	}
	mu.Unlock()
done:
	mu.Unlock()
}

func GotoBack(a int) {
again:
	mu.Lock()
	a--
	if a > 0 {
		goto again
	}
}

func Panic(a int) int {
	mu.Lock()
	defer mu.Unlock()
	if a > 0 {
		mu.Unlock()
		panic("a")
	}
	return a
}

func div(a, b int) int { return a / b }

func catch(err *int) {
	if r := recover(); r != nil {
		*err = 1
	}
}

// The division can panic with the mutex free, and catch does not run.
func Recovered(a, b int) (n int) {
	defer catch(&n)
	mu.Lock()
	defer mu.Unlock()
	mu.Unlock()
	c := div(a, b)
	mu.Lock()
	return c
}

func Fatal(a int) {
	mu.Lock()
	if a > 0 {
		log.Fatal("a")
	}
	mu.Lock()
}

func LocalField() int {
	var s S
	s.mu.Unlock()
	return s.n
}

func LocalFieldValue() int {
	s := S{n: 1}
	defer s.mu.Unlock()
	return s.n
}

func LocalPointer() int {
	s := &S{n: 1}
	s.mu.Unlock()
	return s.n
}

func Copy() int {
	var mu sync.Mutex
	mu.Lock()
	m2 := mu
	m2.Lock()
	return 1
}

func CopyStruct() int {
	var s S
	s.mu.Lock()
	var t = s
	t.mu.Lock()
	return t.n
}

func CopyInLiteral() int {
	var mu sync.Mutex
	mu.Lock()
	s := S{mu: mu}
	s.mu.Lock()
	return s.n
}

func CopyPointer(p *S) int {
	p.mu.Lock()
	s := *p
	s.mu.Lock()
	return s.n
}

func CopyRange(xs []S) int {
	xs[0].mu.Lock()
	for _, x := range xs {
		x.mu.Lock()
	}
	return 1
}

func Index(i int) int {
	var a [4]sync.Mutex
	a[i&3].Lock()
	a[i&3].Unlock()
	a[i&3].Unlock()
	return 1
}

func IndexSlice(i int, xs []S) {
	xs[i].mu.Lock()
	xs[i].mu.Lock()
}

func IndexField(p *P, xs []S) {
	xs[p.n].mu.Lock()
	xs[p.n].mu.Lock()
}

func IndexConversion(i uint8, xs []S) {
	xs[int(i)].mu.Lock()
	xs[int(i)].mu.Lock()
}

// i and j can be equal.
func TwoIndexes(i, j int, xs []S) {
	xs[i].mu.Lock()
	xs[j].mu.Lock()
	xs[j].mu.Unlock()
	xs[i].mu.Unlock()
}

func IndexAndConstant(i int) int {
	var a [4]sync.Mutex
	a[i&3].Lock()
	a[0].Lock()
	return 1
}

func IndexChanges(i int, xs []S) {
	xs[i].mu.Lock()
	i++
	xs[i].mu.Unlock()
}

// The old i can be 0.
func IndexSet(i int, xs []S) {
	xs[i].mu.Lock()
	i = 0
	xs[i].mu.Lock()
}

func IndexSetLocal(i int) int {
	var a [4]sync.Mutex
	a[i&3].Lock()
	i = 0
	a[i&3].Lock()
	return 1
}

// Right in Go, with the next two: go2lean does not follow a mutex that the
// variables name no more.
func LockAll(xs []S) {
	for i := range xs {
		xs[i].mu.Lock()
	}
}

func NextPointer(p *P) {
	p.s.mu.Lock()
	p.s = nil
}

func IndexChangesDeferred(i int, xs []S) {
	xs[i].mu.Lock()
	defer xs[i].mu.Unlock()
	i++
}

func at(i int) int { return i + 1 }

func CallIndex(i int, xs []S) {
	xs[at(i)].mu.Lock()
	xs[at(i)].mu.Lock()
}

func Overwrite(s *S) {
	s.mu.Lock()
	*s = S{n: 2}
	s.mu.Unlock()
}

func OverwriteLocal() int {
	mu := sync.Mutex{}
	mu.Lock()
	mu = sync.Mutex{}
	mu.Unlock()
	return 1
}

func OverwriteFirst(s *S) {
	*s = S{n: 2}
	s.mu.Unlock()
}

func Dereference(m *sync.Mutex) {
	(*m).Lock()
	m.Lock()
}

func AddressOf() {
	var s S
	(&s).mu.Lock()
	s.mu.Lock()
}

func ManyReads() int {
	var rw sync.RWMutex
	for range 20 {
		rw.RLock()
	}
	rw.RUnlock()
	return 1
}

func DeferBetween() int {
	defer mu.Unlock()
	defer mu.Lock()
	defer mu.Lock()
	return 1
}

// go2lean counts eight read locks.
func NineReads() int {
	var rw sync.RWMutex
	rw.RLock()
	rw.RLock()
	rw.RLock()
	rw.RLock()
	rw.RLock()
	rw.RLock()
	rw.RLock()
	rw.RLock()
	rw.RLock()
	rw.RUnlock()
	return 1
}
