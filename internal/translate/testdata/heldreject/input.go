// Package heldreject has functions that write a slice or a map of a parameter
// through a new local that holds it, after they took it out of the parameter
// (issue #1572). A caller with another name for the memory sees the write in
// Go, so it is an error there. A caller with no other name is accepted.
package heldreject

type List struct {
	items []int
	m     map[int]int
	rows  [][]int
}

type Box struct {
	items []int
	n     int
}

type Ints []int

func pointer(l *List) {
	b := &Box{items: l.items}
	l.items = nil
	b.items[0] = 7
}

func Pointer(l *List) int {
	old := l.items
	pointer(l)
	return old[0]
}

func slice(l *List) {
	b := [][]int{l.items}
	l.items = make([]int, 1)
	b[0][0] = 7
}

func Slice(l *List) int {
	old := l.items
	slice(l)
	return old[0]
}

func conv(l *List) {
	b := Ints(l.items)
	l.items = nil
	b[0] = 7
}

func Conv(l *List) int {
	old := l.items
	conv(l)
	return old[0]
}

func copied(l *List) {
	b := make([][]int, 1)
	copy(b, l.rows)
	l.rows = nil
	b[0][0] = 7
}

func Copied(l *List) int {
	old := l.rows
	copied(l)
	return old[0][0]
}

func lit(l *List) {
	f := func() {
		b := &Box{items: l.items}
		l.items = nil
		b.items[0] = 7
	}
	f()
}

func Lit(l *List) int {
	old := l.items
	lit(l)
	return old[0]
}

// own writes only the memory of b, so the old slice is the same after it.
func own(l *List) {
	b := &Box{items: l.items}
	l.items = nil
	b.n = 7
}

func Own(l *List) int {
	old := l.items
	own(l)
	return old[0]
}

// Alone has no other name for the slice.
func Alone(l *List) int {
	pointer(l)
	return len(l.items)
}
