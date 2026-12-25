// Package input has operations on a value of a type parameter with a union of
// integer types, in code that is translated once for all the types.
package input

type position interface{ uint16 | int32 }

type Table[T position] struct{ last []T }

func (t Table[T]) Add(x T) T { return x + x }

func (t Table[T]) Neg(x T) T { return -x }

func (t Table[T]) Inc(x T) T {
	x++
	return x
}

func (t Table[T]) AddTo(x T) T {
	x += x
	return x
}

func (t Table[T]) Shift(x T) int { return 1 << x }

func (t Table[T]) Shifted(x T) T { return x << 1 }

func (t Table[T]) Less(x T) bool { return x < t.last[0] }

func (t Table[T]) Small(x T) T { return min(x, x) }

func (t Table[T]) Float(x T) float64 { return float64(x) }

func (t Table[T]) Text(x T) string { return string(rune(x)) + string(x) }

func (t Table[T]) Kind(x T) int {
	switch any(x).(type) {
	case uint16:
		return 1
	}
	return 0
}

// Each is translated once for each type, so a Table cannot call it.
func Each[T position](b []byte, i T) byte { return b[i] }

func (t Table[T]) Instance(b []byte, x T) byte { return Each(b, x) }

// Mixed has a union with a type that is not an integer.
type Mixed[T string | int] struct{ x T }

func (m Mixed[T]) Get() T { return m.x }

// Key can be compared in Go, but a generic struct has no equality in the model.
type Key[T position] struct{ x T }

type Holder struct{ k Key[int32] }

func SameKey(a, b Key[int32]) bool { return a == b }

func SameHolder(a, b Holder) bool { return a != b }
