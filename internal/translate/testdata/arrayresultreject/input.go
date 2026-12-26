// Package arrayresultreject has functions with a result that is a slice of an
// array in the memory of a parameter. In Go a write of the array changes the
// result, and the model has two values, so each one is an error.
package arrayresultreject

type S struct {
	arr [8]byte
	n   int
}

type P struct{ s *S }

type L struct{ list []S }

type Q struct{ b []byte }

type Bytes []byte

//lean:ensures true
func id(b []byte) []byte { return b[:4] }

//lean:ensures true
func same[T any](b []T) []T { return b }

//lean:ensures true
func me(s *S) *S { return s }

//lean:ensures true
func (b Bytes) half() Bytes { return b[:4] }

//lean:trusted
func view(b []byte) []byte { return b }

//lean:ensures true
func (s *S) Call() []byte { return id(s.arr[:]) }

//lean:ensures true
func (s *S) Nested() []byte { return id(id(s.arr[:])[1:]) }

//lean:ensures true
func (s *S) Local() []byte {
	b := id(s.arr[:])
	return b
}

//lean:ensures true
func (s *S) Named() (b []byte) {
	b = id(s.arr[2:])
	return
}

//lean:ensures true
func (s *S) Two() (int, []byte) { return 1, id(s.arr[:]) }

//lean:ensures true
func (s *S) Field() Q { return Q{b: id(s.arr[:])} }

//lean:ensures true
func (s *S) Generic() []byte { return same(s.arr[:]) }

//lean:ensures true
func (s *S) Method() Bytes { return Bytes(s.arr[:]).half() }

//lean:ensures true
func (s *S) View() []byte { return view(s.arr[:]) }

//lean:trusted
func (s *S) Trusted() []byte { return view(s.arr[:]) }

//lean:ensures true
func (p *P) Deep() []byte { return id(p.s.arr[:]) }

//lean:ensures true
func (l *L) Elem() []byte { return id(l.list[0].arr[:]) }

//lean:ensures true
func Result(s *S) []byte { return id(me(s).arr[:]) }

// The result is not in the memory of a parameter, or nothing gives it back.

//lean:ensures true
func (s S) Copy() []byte { return id(s.arr[:]) }

//lean:ensures true
func New() []byte {
	s := &S{}
	return id(s.arr[:])
}

//lean:ensures true
func (s *S) Len() int { return len(id(s.arr[:])) }

//lean:ensures true
func (s *S) Read() byte {
	b := id(s.arr[:])
	return b[0]
}

//lean:ensures true
func Slice(q *Q) []byte { return id(q.b[:]) }
