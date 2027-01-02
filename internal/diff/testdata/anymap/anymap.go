// Package anymap has maps with an any key (issue #340).
package anymap

type Kind int

type P struct {
	X int
	S string
}

type Map struct{ m map[any]any }

func New() *Map { return &Map{m: make(map[any]any)} }

func (m *Map) Put(k, v any) { m.m[k] = v }

func (m *Map) Get(k any) (v any, found bool) {
	v, found = m.m[k]
	return
}

func (m *Map) Remove(k any) { delete(m.m, k) }

func (m *Map) Size() int { return len(m.m) }

func (m *Map) Keys() []any {
	keys := make([]any, m.Size())
	count := 0
	for k := range m.m {
		keys[count] = k
		count++
	}
	return keys
}

func Types(n int) int {
	m := map[any]int{1: 10, int64(1): 20, "1": 30, Kind(1): 40, nil: 50, P{1, "a"}: 60, true: 70}
	m[n] += 5
	m[Kind(n)]++
	return len(m)*1000 + m[1] + m[int64(1)] + m[Kind(1)] + m[P{1, "a"}] + m[P{1, "b"}] + m[nil]
}

func Dup(a, b int) int {
	m := map[any]int{}
	m[a] = 1
	m[b] = 2
	delete(m, a)
	if v, ok := m[b]; ok {
		return v
	}
	return -len(m)
}

func Nil(n int) int {
	var m map[any]int
	if m == nil && m[n] == 0 {
		return len(m)
	}
	return 7
}

func NilPut(n int) int {
	var m map[any]int
	m[n] = 1
	return 1
}

func Sum(n int) int {
	m := map[any]int{n: 1, "a": n, Kind(n): 3}
	s := 0
	for k, v := range m {
		if _, ok := k.(Kind); ok {
			s += 100
		}
		s += v
	}
	return s
}

func Order(n int) int {
	m := map[any]string{}
	m[n] = "a"
	m[n] = "b"
	m[nil] = "c"
	v, ok := m[Kind(n)]
	if ok || v != "" {
		return -1
	}
	return len(m)*10 + len(m[n]+m[nil])
}

func Struct(a, b int) bool {
	m := map[any]bool{P{a, "x"}: true}
	return m[P{b, "x"}]
}

func Inner(a, b int) int {
	m := map[string]map[any]int{"k": {a: 1}}
	return m["k"][b] + len(m["none"])
}

type Box struct{ V any }

func WithErr(n int) (r int) {
	m := map[any]int{}
	if n > 0 {
		m[Box{errText("x")}] = 1
	} else {
		m[Box{n}] = 1
	}
	return len(m)
}

type errText string

func (e errText) Error() string { return string(e) }
