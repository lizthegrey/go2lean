// Package mutexnewreject has misuses of the mutex of a new value, and copies
// and overwrites of a locked mutex (issue #972). Go ends each function with a
// fatal error or a deadlock, but for the ones that say so.
package mutexnewreject

import (
	"maps"
	"slices"
	"sync"
)

type S struct {
	mu sync.Mutex
	n  int
}

type P struct {
	s  *S
	mu *sync.Mutex
	n  int
}

func use(s *S) int { return s.n }

func useValue(s S) int { return s.n }

func fill(xs []S) {}

// The value escapes after the misuse.

func ReturnPointer() *S {
	s := &S{n: 1}
	s.mu.Unlock()
	return s
}

func ReturnValue() S {
	var s S
	s.mu.Unlock()
	return s
}

func ReturnNew() *sync.Mutex {
	mu := new(sync.Mutex)
	mu.Unlock()
	return mu
}

func ReturnDeferred() *S {
	s := &S{n: 1}
	defer s.mu.Unlock()
	return s
}

func StoreAfter(p *P) {
	s := &S{n: 1}
	s.mu.Unlock()
	p.s = s
}

func CallAfter() int {
	s := &S{n: 1}
	s.mu.Unlock()
	return use(s)
}

func LiteralAfter() int {
	s := S{n: 1}
	s.mu.Unlock()
	f := func() int { return s.n }
	return f()
}

// The value escapes on one path, or no call follows.

func CallOnOnePath(a bool) int {
	s := &S{n: 1}
	if a {
		use(s)
	}
	s.mu.Unlock()
	return s.n
}

func StoreThenUnlock(p *P) {
	s := &S{n: 1}
	p.s = s
	s.mu.Unlock()
}

func LiteralBefore() int {
	s := S{n: 1}
	f := func() int { return s.n }
	s.mu.Unlock()
	return f()
}

func OtherCall(p *S) int {
	s := &S{n: 1}
	n := use(p)
	s.mu.Unlock()
	return n + s.n
}

func CallWhileLocked() int {
	s := &S{n: 1}
	s.mu.Lock()
	n := use(s)
	s.mu.Lock()
	return n
}

// The call is in the literal, which does not run.
func CallInLiteral() int {
	s := S{n: 1}
	n := 1
	f := func() int { return s.n + useInt(n) }
	s.mu.Unlock()
	return f()
}

func useInt(n int) int { return n }

func CompareNil(p *S) int {
	s := &S{n: 1}
	if s == nil {
		return 0
	}
	n := use(p)
	s.mu.Unlock()
	return n
}

func NewInLoop(n int) int {
	t := 0
	for i := range n {
		s := &S{n: i}
		s.mu.Unlock()
		t += use(s)
	}
	return t
}

// More forms of a new value.

func Make() int {
	ms := make([]sync.Mutex, 2)
	ms[0].Unlock()
	return 1
}

func MakeIndex(n int) int {
	xs := make([]S, n)
	for i := range xs {
		xs[i].mu.Unlock()
	}
	return 1
}

func Inner() int {
	p := P{s: &S{}}
	p.s.mu.Unlock()
	return 1
}

func InnerPointer() int {
	p := &P{n: 1, s: &S{n: 2}}
	p.s.mu.Unlock()
	return 1
}

func InnerPosition() int {
	p := P{&S{}, nil, 1}
	p.s.mu.Unlock()
	return 1
}

func InnerMutex() int {
	p := P{mu: &sync.Mutex{}}
	p.mu.Unlock()
	return 1
}

func InnerWrite(p *P) {
	p.s = &S{}
	p.s.mu.Unlock()
}

func SliceLiteral() int {
	xs := []S{{}}
	xs[0].mu.Unlock()
	return 1
}

func PointersLiteral() int {
	xs := []*S{{n: 1}, {n: 2}}
	xs[1].mu.Unlock()
	return 1
}

func ArrayLiteral() int {
	xs := [2]S{{n: 1}, {n: 2}}
	xs[1].mu.Unlock()
	return 1
}

func Append() int {
	var xs []S
	xs = append(xs, S{n: 1})
	xs[0].mu.Unlock()
	return 1
}

func Named() (result int, s S) {
	s.mu.Unlock()
	return 1, S{}
}

func Zero() int {
	var p struct{ in S }
	p.in.mu.Unlock()
	return 1
}

// Copies of a locked mutex.

func ConvertMutex() int {
	var m sync.Mutex
	m.Lock()
	m2 := sync.Mutex(m)
	m2.Lock()
	return 1
}

func ConvertStruct() int {
	var s S
	s.mu.Lock()
	t := S(s)
	t.mu.Lock()
	return t.n
}

func ConvertAny() int {
	var s S
	s.mu.Lock()
	x := any(s)
	t := x.(S)
	t.mu.Lock()
	return t.n
}

func AppendCopy() int {
	var s S
	s.mu.Lock()
	var xs []S
	xs = append(xs, s)
	xs[0].mu.Lock()
	return 1
}

func AppendSlice(xs []S) int {
	xs[0].mu.Lock()
	ys := append([]S{}, xs...)
	ys[0].mu.Lock()
	return 1
}

func AppendGrow(xs []S) int {
	xs[0].mu.Lock()
	ys := append(xs, S{})
	ys[0].mu.Lock()
	return 1
}

func CopyFrom(xs []S) int {
	xs[0].mu.Lock()
	ys := make([]S, len(xs))
	copy(ys, xs)
	ys[0].mu.Lock()
	return 1
}

func Clone(xs []S) int {
	xs[0].mu.Lock()
	ys := slices.Clone(xs)
	ys[0].mu.Lock()
	return 1
}

// The result of the call is right in Go: go2lean rejects the argument.
func Argument(s *S) int {
	s.mu.Lock()
	n := useValue(*s)
	s.mu.Unlock()
	return n
}

// Overwrites of a locked mutex.

func Clear(xs []S) {
	xs[0].mu.Lock()
	clear(xs)
	xs[0].mu.Unlock()
}

func CopyTo(xs, ys []S) {
	xs[0].mu.Lock()
	copy(xs, ys)
	xs[0].mu.Unlock()
}

func Reverse(xs []S) {
	xs[0].mu.Lock()
	slices.Reverse(xs)
	xs[0].mu.Unlock()
}

func ReversePointers(xs []*S) {
	xs[0].mu.Lock()
	slices.Reverse(xs)
	xs[0].mu.Unlock()
}

func CopyPointers(xs, ys []*S) {
	xs[0].mu.Lock()
	copy(xs[:1], ys)
	xs[0].mu.Unlock()
}

func AppendOver(xs []*S, s *S) {
	xs[0].mu.Lock()
	_ = append(xs[:0], s)
	xs[0].mu.Unlock()
}

// Right in Go, for a map with no locked mutex.
func CloneMap(m map[int]S) map[int]S { return maps.Clone(m) }

// One mutex, perhaps, with two indexes.

func WriteElement(i int, xs []S) {
	xs[i].mu.Lock()
	xs[0] = S{}
	xs[i].mu.Lock()
}

func DeferOther(i, j int, xs []S) {
	xs[i].mu.Lock()
	defer xs[j].mu.Unlock()
	xs[i].mu.Unlock()
}

func LenTwice(xs []S) {
	xs[len(xs)-1].mu.Lock()
	xs[len(xs)-1].mu.Lock()
}

func LenChanges(xs []S) {
	xs[len(xs)-1].mu.Lock()
	xs = xs[:1]
	xs[len(xs)-1].mu.Unlock()
}

func call(f func() int) int { return f() }

// Right in Go: go2lean does not follow a jump to a label in a literal.
func LabelInLiteral(n int) int {
	return call(func() int {
		var mu sync.Mutex
	outer:
		for range n {
			for range n {
				mu.Lock()
				mu.Unlock()
				continue outer
			}
		}
		return 1
	})
}

// A deferred call has not run.

func read(s *S) {}

func DeferAfterEscape() int {
	s := &S{}
	defer read(s)
	s.mu.Unlock()
	return 1
}

func DeferLiteral() int {
	s := &S{}
	defer func() { read(s) }()
	s.mu.Unlock()
	return 1
}

// A copy from a map or an interface, with ok.

func MapCommaOk() int {
	m := map[string]S{}
	x, _ := m["a"]
	x.mu.Unlock()
	return 1
}

func AssertCommaOk() int {
	v := any(S{})
	x, _ := v.(S)
	x.mu.Unlock()
	return 1
}

func VarCommaOk() int {
	m := map[string]S{}
	var x, _ = m["a"]
	x.mu.Unlock()
	return 1
}

func TypeSwitch() int {
	v := any(S{})
	switch x := v.(type) {
	case S:
		x.mu.Unlock()
	}
	return 1
}

// The new element of a slice, and a field of a new value.

type Q struct {
	xs []S
}

func AppendedElement(p *Q) int {
	p.xs = append(p.xs, S{})
	p.xs[len(p.xs)-1].mu.Unlock()
	return 1
}

func FieldOfLiteral() int {
	s := P{s: &S{}}.s
	s.mu.Unlock()
	return 1
}

func FieldOfPointer() int {
	s := (&P{s: &S{}}).s
	s.mu.Unlock()
	return 1
}

// A method with a value receiver cannot lock the mutex of the caller.

func (s S) get() int { return s.n }

func ValueReceiver() int {
	s := &S{n: 1}
	n := s.get()
	s.mu.Unlock()
	return n
}

// Right in Go, and right for the mutex check: each has another error only.

type R struct {
	xs []*S
}

func lock(s *S) { s.mu.Lock() }

func take(s *S) bool {
	s.mu.Lock()
	return true
}

func DeferArgument() int {
	s := &S{n: 1}
	defer ignore(take(s))
	s.mu.Unlock()
	return 1
}

func ignore(ok bool) {}

func CallAfterDefer() int {
	s := &S{n: 1}
	defer read(s)
	lock(s)
	s.mu.Unlock()
	return 1
}

// AppendOld is right for a caller that holds the mutex of the last element.
func AppendOld(p *R, s *S) {
	p.xs = append(p.xs, s)
	p.xs[len(p.xs)-1].mu.Unlock()
}

func (p P) lockInner() int {
	p.s.mu.Lock()
	return p.n
}

func ValueReceiverInner() int {
	p := &P{s: &S{n: 1}}
	n := p.lockInner()
	p.s.mu.Unlock()
	return n
}

// Issue #1353: a mutex in the key of a range, and in an element of a literal.

func RangeKey(m map[S]int) int { // fatal for a map with one key
	for k := range m {
		k.mu.Unlock()
		k.mu.Lock()
	}
	return 1
}

func RangeSeqCopy(xs []S) int { // right in Go if each mutex is free
	n := 0
	for s := range slices.Values(xs) {
		n += s.n
	}
	return n
}

func IndexOfLiteral() int {
	s := []*S{&S{n: 1}}[0]
	s.mu.Unlock()
	return s.n
}

func IndexOfArrayLiteral() int {
	s := [1]*S{&S{n: 1}}[0]
	s.mu.Unlock()
	return s.n
}

func IndexOfArrayPointer() int {
	s := (&[1]*S{&S{n: 1}})[0]
	s.mu.Unlock()
	return s.n
}

func SliceOfLiteral() int {
	s := []*S{&S{n: 1}, &S{n: 2}}[1:][0]
	s.mu.Unlock()
	return s.n
}

func SliceOfArrayPointer() int {
	s := (&[2]*S{&S{n: 1}, &S{n: 2}})[1:][0]
	s.mu.Unlock()
	return s.n
}

func RangeOfLiteral() int {
	for _, s := range []*S{&S{n: 1}} {
		s.mu.Unlock()
		s.mu.Lock()
	}
	return 1
}

// A deferred call of a function does not count as a Lock.

func (s *S) size() int { return s.n }

func DeferReader() int { // there is no Lock
	s := &S{n: 1}
	defer s.mu.Unlock()
	defer s.size()
	return 1
}

func lockMutex(mu *sync.Mutex) { mu.Lock() }

func DeferLock() int { // right in Go: go2lean does not look into lockMutex
	mu := &sync.Mutex{}
	defer mu.Unlock()
	defer lockMutex(mu)
	return 1
}
