// Package heapany has a linked list and a tree whose nodes hold any (#1566), as the lists
// and the trees of emirpasic/gods.
package heapany

//lean:heap
type element struct {
	value any
	prev  *element
	next  *element
}

type List struct {
	first, last *element
	size        int
}

type Point struct {
	X, Y int
	Name string
}

type Kind int

type Pair struct {
	K Kind
	V any
}

func (l *List) Add(v any) {
	e := &element{value: v, prev: l.last}
	if l.size == 0 {
		l.first = e
		l.last = e
	} else {
		l.last.next = e
		l.last = e
	}
	l.size++
}

func (l *List) Get(i int) (any, bool) {
	if i < 0 || i >= l.size {
		return nil, false
	}
	e := l.first
	//lean:invariant 0 <= n && n <= i
	//lean:decreases i - n
	for n := 0; n != i; n++ {
		if e == nil {
			return nil, false
		}
		e = e.next
	}
	if e == nil {
		return nil, false
	}
	return e.value, true
}

func (l *List) Set(i int, v any) {
	if i == 0 && l.first != nil {
		l.first.value = v
	} else if l.last != nil {
		l.last.value = v
	}
}

func code(v any) int {
	switch x := v.(type) {
	case nil:
		return 1
	case int:
		return x * 3
	case string:
		return len(x) + 5
	case bool:
		if x {
			return 7
		}
		return 8
	case Kind:
		return int(x)*3 + 1
	case Point:
		return x.X*3 + x.Y + len(x.Name)
	case Pair:
		if k, ok := x.V.(int); ok {
			return int(x.K) + k
		}
		return int(x.K) - 1
	}
	return 9
}

func pick(k, a int, s string) any {
	switch (k%8 + 8) % 8 {
	case 0:
		return nil
	case 1:
		return a
	case 2:
		return s
	case 3:
		return a > 3
	case 4:
		return Kind(a)
	case 5:
		return Point{a, k, s}
	case 6:
		return Pair{Kind(k), a}
	}
	return Pair{Kind(k), Point{a, a, s}}
}

// Values puts values of all kinds in a list and reads them.
func Values(a, b, c, i, x int, s string) int {
	l := &List{}
	l.Add(pick(a, x, s))
	l.Add(pick(b, x+1, s))
	l.Add(pick(c, x+2, s))
	i = (i%4 + 4) % 4
	v, ok := l.Get(i)
	if !ok {
		return -1
	}
	l.Set(i, pick(a+1, x, s))
	w, _ := l.Get(0)
	return code(v)*11 + code(w)
}

// Second has two names for one node.
func Second(a, b, x int, s string) int {
	l := &List{}
	l.Add(pick(a, x, s))
	e := l.first
	e.value = pick(b, x, s)
	v, _ := l.Get(0)
	l.first.value = x
	return code(v)*7 + code(e.value)
}

// Any gives the value back.
func Any(k, a int, s string) bool {
	l := &List{}
	l.Add(pick(k, a, s))
	v, _ := l.Get(0)
	_, ok := v.(Point)
	return ok
}
