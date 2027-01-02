// Package sharekeysreject has values with many parts of one memory. The check of pairs keeps
// equal parts once or twice (issue #1973), and each of these has parts that are almost equal. Go
// sees the last write through both names.
package sharekeysreject

type S[T any] struct{ xs []T }

func (s *S[T]) Push(v T) { s.xs = append(s.xs, v) }

func three(v []int) ([]int, []int, []int) { return v, v, v }

// Third: the parts of the results differ only in their place in them.
func Third() int {
	v := []int{1}
	_, _, c := three(v)
	s := &S[[]int]{}
	s.Push(c)
	s.xs[0][0] = 7
	return v[0]
}

func (s *S[T]) PushAll(vs ...T) {
	for _, v := range vs {
		s.xs = append(s.xs, v)
	}
}

// Vars: the parts of an argument differ only in the variable that they come from.
func Vars() int {
	u, v, w := []int{1}, []int{2}, []int{3}
	s := &S[[]int]{}
	s.PushAll(u, v, w)
	s.xs[2][0] = 7
	return w[0]
}

type Q struct{ a, b, c, d []int }

func (q *Q) from(b bool) {
	if b {
		q.a = q.b
		q.b = nil
	} else {
		q.a = q.c
		q.c = nil
	}
}

func (q *Q) to(b bool) {
	if b {
		q.a = q.c
	} else {
		q.b = q.c
	}
	q.c = nil
}

// From: two moves of a call differ only in the place that they move from.
func From() int {
	v := []int{1}
	q := &Q{[]int{5}, []int{2}, v, v}
	q.from(false)
	q.a[0] = 7
	return q.d[0]
}

// To: two moves of a call differ only in the place that they move to.
func To() int {
	v := []int{1}
	q := &Q{[]int{5}, []int{2}, v, v}
	q.to(false)
	q.b[0] = 7
	return q.d[0]
}
