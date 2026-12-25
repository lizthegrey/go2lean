// Package unionswitch has type switches on the type parameter of a generic struct.
package unionswitch

type position interface{ uint16 | int32 }

type table[T position] struct {
	chain [4]T
	runs  int
	start int
}

func (t *table[T]) step(k, x int) int {
	n := t.runs
	t.runs++
	switch u := any(t).(type) {
	case *table[int32]:
		u.chain[k] = int32(x)
		n += int(u.chain[0])
		u.runs += 10
	case *table[uint16]:
		if x > 3 {
			u.chain[k] = uint16(x)
			u.runs += 100
			n += int(u.chain[k])
		} else {
			u.start = n + x
		}
	}
	switch any(t).(type) {
	case *table[uint16]:
		t.runs *= 2
	default:
		t.start--
	}
	return n + t.runs + int(t.chain[k])
}

func (t *table[T]) many(xs []int) int {
	n := 0
	//lean:decreases len(xs) - i
	for i := 0; i < len(xs); i++ {
		if xs[i] < 0 {
			switch t := any(t).(type) {
			case *table[uint16]:
				t.runs = xs[i]
				t.addTo(i)
			}
			continue
		}
		n = n*31 + t.step(i&3, xs[i])
	}
	return n
}

func (t *table[T]) addTo(n int) { t.runs += n }

func (t *table[T]) sum() int {
	return int(t.chain[0]) + 3*int(t.chain[1]) + 5*int(t.chain[2]) + 7*int(t.chain[3]) + 11*t.runs + 13*t.start
}

func Small(xs []int) (int, int) {
	var t table[uint16]
	n := t.many(xs)
	return n, t.sum()
}

func Large(xs []int) (int, int) {
	var t table[int32]
	n := t.many(xs)
	return n, t.sum()
}

func Kept(xs []int, k int) (n, m int) {
	t := &table[uint16]{runs: 3, start: 9}
	n = safe(t, xs, k)
	return n, t.start
}

func safe[T position](t *table[T], xs []int, k int) (n int) {
	defer stop(&n)
	return t.runs + xs[k]
}

func stop(n *int) {
	if recover() != nil {
		*n = -1
	}
}
