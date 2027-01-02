// Package input has a generic struct whose constraint is a union of integer
// types. Its methods, and the functions that take one, are translated once.
package input

type position interface{ uint16 | int32 }

type table[T position] struct {
	slots [8]T
	last  []T
	start int
}

// filled is a definition for contracts.
//
//lean:def n.toInt < t.last.size ∧ ∀ k : Nat, k < t.last.size → 0 ≤ GoInteger.toGoInt (t.last.at! k)
func filled[T position](t table[T], n int) bool { return false }

// at is a definition with a receiver.
//
//lean:def GoInteger.toGoInt (((t.getD default).last).at! i.toInt.toNat)
func (t *table[T]) at(i int) int { return 0 }

// next reads the table.
//
//lean:trusted
//lean:requires t != nil
//lean:ensures result >= 0
func (t *table[T]) next(i int) int { return int(t.slots[i&7]) }

// size does not use a value of T.
func (t *table[T]) size() int { return len(t.last) }

// get converts an element.
//
//lean:requires t != nil
//lean:requires 0 <= i && i < len(t.last)
//lean:ensures result == t.at(i)
func (t *table[T]) get(i int) int { return int(t.last[i]) }

// put has contracts that read values of T.
//
//lean:requires 0 <= i && i < len(old) && x > 0
//lean:ensures len(result) == len(old) && result[i] == x && int(result[i]) > 0
func put[T position](t *table[T], old []T, i int, x T) []T {
	out := make([]T, len(old))
	copy(out, old)
	out[i] = x
	return out
}

// walk passes the table on.
//
//lean:requires t != nil && t.start >= 0 && t.start < 100
func walk[T position](t *table[T], n int) int {
	total := t.start
	if n > 0 {
		total += t.next(n) & 7
	}
	return total
}

// fresh has values of T: a zero value, a conversion, a comparison and a place.
func fresh[T position](t table[T], x int) (T, bool) {
	var zero T
	y := T(x)
	xs := []T{y, zero, T(7)}
	return xs[0], y == zero
}

func same[K comparable](a, b K) bool { return a == b }

// firstSame calls a function whose constraint is comparable.
func firstSame[T position](t table[T], a, b T) bool { return same(a, b) }

// wide has a value of each type of the union.
//
//lean:requires n >= 0
func wide(small *table[uint16], big *table[int32], n int) int {
	if small == nil || big == nil || small.start != 0 || big.start != 0 {
		return 0
	}
	if n > 10 {
		return walk(small, n)
	}
	return walk[int32](big, n)
}

// index is translated once for each type: it has no struct of T.
//
//lean:may_panic
func index[T position](b []byte, i T) byte { return b[i] }

// constants have values of T from constants.
func (t *table[T]) constants(x T) (T, bool) {
	var y T = 5
	switch x {
	case 1:
		return 7, false
	}
	return y, x == 0
}

// places uses x as an index, a bound and a length.
//
//lean:requires 0 <= x && int(x) < len(b)
func (t *table[T]) places(b string, x T) (byte, string, []int) {
	return b[x], b[:x], make([]int, x)
}

// holder has a generic struct, and outer one behind a pointer: neither has a
// Repr or an equality, as table has none.
type holder struct {
	t table[int32]
	n int
}

type outer struct{ h *holder }

//lean:requires o.h != nil && o.h.t.start == 3
//lean:ensures result == 3
func startOf(o outer) int { return o.h.t.start }

// small is a definition with an int parameter.
//
//lean:def k.toInt < xs.size → (xs.at! k.toInt.toNat).toInt < 10
func small(xs []int32, k int) bool { return false }

// firstSmall gives the variable of a quantifier to a definition.
//
//lean:requires len(xs) > 0 && forall k int :: k >= 0 && k < len(xs) ==> small(xs, k)
//lean:ensures result < 10
func firstSmall(xs []int32) int32 { return xs[0] }
