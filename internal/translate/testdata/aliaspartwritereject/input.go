// Package aliaspartwritereject writes the elements of a slice through a part of it, while
// a name of an element lives (#1687). The name keeps the old element in Go.
package aliaspartwritereject

import "slices"

type N struct{ k int }

type T struct {
	ps []*N
	rs [][]int
}

func nn(k int) *N { return &N{k: k} }

func set(s []*N) { s[0] = nn(5) }

func Copy() int {
	ps := []*N{nn(1), nn(2)}
	n := ps[1]
	copy(ps[1:], []*N{nn(3)})
	n.k = 8
	return ps[1].k
}

func Clear() int {
	ps := []*N{nn(1), nn(2)}
	n := &ps[1].k
	clear(ps[1:])
	*n = 8
	return *n
}

func Call() int {
	ps := []*N{nn(1), nn(2)}
	n := ps[1]
	set(ps[1:])
	n.k = 8
	return ps[1].k
}

func Library() int {
	ps := []*N{nn(1), nn(2), nn(3)}
	n := ps[1]
	slices.Reverse(ps[1:])
	n.k = 8
	return ps[1].k
}

func Index() int {
	ps := []*N{nn(1), nn(2)}
	n := ps[1]
	ps[1:][0] = nn(5)
	n.k = 8
	return ps[1].k
}

func PartOfPart() int {
	ps := []*N{nn(1), nn(2), nn(3)}
	n := &ps[2].k
	copy(ps[1:][1:], []*N{nn(5)})
	*n = 8
	return ps[2].k
}

func Field(t *T) int {
	n := &t.ps[1].k
	copy(t.ps[1:], []*N{nn(3)})
	*n = 8
	return t.ps[1].k
}

func Rows(t *T) int {
	r := t.rs[1][0:1]
	copy(t.rs[1:], [][]int{{5}})
	r[0] = 8
	return t.rs[1][0]
}
