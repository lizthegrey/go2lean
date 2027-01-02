// Package heapanyreject puts memory in an any, or takes it out, in a package with an any in
// a //lean:heap node (#1566).
package heapanyreject

import "errors"

//lean:heap
type node struct {
	value any
	next  *node
}

type S struct{ xs []int }

type Deep struct{ a [2]S }

type Getter interface{ Get() int }

type G struct{ n int }

func (g G) Get() int { return g.n }

//lean:heap
type keyed struct{ m map[any]int }

func Store(n *node, xs []int) int {
	n.value = S{xs}
	xs[0] = 9
	return len(xs)
}

func Array(n *node, xs []int) { n.value = Deep{[2]S{{xs}, {xs}}} }

func Local(xs []int) any { return S{xs} }

func Read(n *node) int {
	if s, ok := n.value.(S); ok {
		return len(s.xs)
	}
	return 0
}

func Switch(v any) int {
	switch v.(type) {
	case S:
		return 1
	case error:
		return 2
	}
	return 3
}

func Method(n *node) int {
	if g, ok := n.value.(Getter); ok {
		return g.Get()
	}
	return 0
}

func Error(n *node) { n.value = errors.New("x") }

func FromError(n *node, err error) { n.value = err }

func ToAny(err error) bool {
	_, ok := err.(any)
	return ok
}
