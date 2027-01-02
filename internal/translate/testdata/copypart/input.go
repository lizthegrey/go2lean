// Package copypart copies a part of a slice whose elements can hold memory (issue #1566).
package copypart

type T struct{ xs []int }

type L struct {
	t []T
	a []any
	n int
}

// Values is that of the array list of emirpasic/gods.
//
//lean:may_panic
func (l *L) Values() []any {
	r := make([]any, l.n, l.n)
	copy(r, l.a[:l.n])
	return r
}

//lean:may_panic
func (l *L) Tail() []T { r := make([]T, len(l.t)-1); copy(r, l.t[1:]); return r }

// Read makes no write after the copy.
//
//lean:may_panic
func Read(l *L) int { r := l.Tail(); return len(r[0].xs) + len(l.t[1].xs) }

//lean:may_panic
func Generic[E any](a []E, i int) []E { r := make([]E, 1); copy(r, a[i:i+1]); return r }
