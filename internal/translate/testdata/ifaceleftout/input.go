package ifaceleftout

// Code that is left out gives Go a value of a type that is left out. The
// contract of Go is for each value of the interface, so go2lean cannot leave out
// only the case (issue #918).

type Doer interface{ Do(b []int) }

type Kept struct{ n int }

func (Kept) Do(b []int) {}

type E struct{ X int }

func (E) Do(b []int) { b[0] = 2 }

// Lost gets Do from the field E, and go2lean has no such fields.
type Lost struct{ E }

//lean:trusted
func Call(i Doer, b []int) { i.Do(b) }

//lean:ensures result == 1
func Go(ys []int, i Doer) int {
	if len(ys) == 0 || ys[0] != 1 {
		return 1
	}
	Call(i, ys)
	return ys[0]
}

func Run() int {
	ys := []int{1}
	return Go(ys, Lost{})
}
