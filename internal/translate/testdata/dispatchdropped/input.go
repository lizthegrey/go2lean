// Package dispatchdropped leaves out a method that an interface dispatches to, and with it each
// function that calls the method through the interface (issue #1879).
package dispatchdropped

type I interface {
	M(v int)
	N() int
}

type A struct{ S []int }

// M is left out: it writes through a parameter.
func (a A) M(v int) { a.S[0] = v }

func (a A) N() int { return len(a.S) }

type B struct{ n int }

func (b B) M(v int) {}

func (b B) N() int { return b.n }

// Use is left out with A.M.
func Use(i I) { i.M(1) }

// UseUse is left out with Use.
func UseUse(i I) { Use(i) }

// Count is in the model: it calls another method.
func Count(i I) int {
	if i == nil {
		return 0
	}
	return i.N()
}

//lean:ensures result == n
func Kept(n int) int { return n }
