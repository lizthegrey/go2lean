// Package loopmeasurereject has loops that count, and for which go2lean does not supply a measure
// (issue #1829): the body can change the variable or the bound, or the bound is not simple.
package loopmeasurereject

type buf struct {
	b []int
	n int
}

func (b *buf) grow() { b.n++ }

func (b buf) size() int { return b.n }

func more(b *buf) { b.n++ }

var limit = 10

func raise() { limit++ }

func Var(n int) {
	for i := 0; i < n; i++ {
		i--
	}
}

func Bound() {
	x := []int{1}
	for i := 0; i < len(x); i++ {
		x = append(x, 1)
	}
}

func Field(b buf) {
	for i := 0; i < b.n; i++ {
		b.n++
	}
}

func Method(b *buf) {
	for i := 0; i < b.n; i++ {
		b.grow()
	}
}

func Argument(b *buf) {
	for i := 0; i < b.n; i++ {
		more(b)
	}
}

func Address(n int) {
	for i := 0; i < n; i++ {
		p := &n
		*p++
	}
}

func Range(x []int, n int) {
	for i := 0; i < n; i++ {
		for n = range x {
		}
	}
}

func Package() {
	for i := 0; i < limit; i++ {
		raise()
	}
}

func Call(b buf) {
	for i := 0; i < b.size(); i++ {
	}
}

func Itself(n int) {
	for i := 0; i < i+n; i++ {
	}
}

func Product(n int) {
	for i := 0; i < 2*n; i++ {
	}
}

func Away(n int) {
	for i := 0; i < n; i-- {
	}
}

func Other(n int) {
	j := 0
	for i := 0; i < n; j++ {
		i += j
	}
}

func Equal(n int) {
	for i := 0; i != n; i++ {
	}
}

func Step(n int) {
	for i := 0; i < n; i *= 2 {
	}
}

func Inc(p *int) { *p++ }

func FieldAddress(b buf) {
	for i := 0; i < b.n; i++ {
		Inc(&b.n)
	}
}

func SecondName(b *buf) {
	for i := 0; i < b.n; i++ {
		c := b
		c.n++
	}
}

func Up(n int) {
	for i := 0; i > n; i++ {
	}
}

func OtherPost(n int) {
	j := 0
	for i := 0; i < n; j++ {
	}
}

func SecondLater(b *buf, d *buf) {
	for i := 0; i < b.n; i++ {
		d = b
		d.n++
	}
}

func MapLen(m map[int]int) {
	for i := 0; i < len(m); i++ {
		m[i] = 1
	}
}

// A continue goes around the step.
func Continue(x []int) {
	i := 0
	for i < len(x) {
		if x[i] == 0 {
			continue
		}
		i++
	}
}

// Not each pass has the step.
func Sometimes(x []int) {
	i := 0
	for i < len(x) {
		if x[i] == 0 {
			i++
		}
	}
}

// Two steps can go past the largest int.
func Twice(x []int) {
	i := 0
	for i < len(x) {
		i++
		i++
	}
}

func TwiceWithPost(x []int) {
	for i := 0; i < len(x); i++ {
		i++
	}
}

// The step has a variable of its own.
func Inner(n int) {
	i := 0
	for i < n {
		i := 0
		i++
	}
}

// Or is not and.
func Or(n int, ok bool) {
	for i := 0; i < n || ok; i++ {
	}
}

func WrongWay(n int) {
	i := 0
	for i < n {
		i--
	}
}

// The step is not the last change of i.
func After(n int) {
	i := 0
	for i < n {
		i++
		i = 0
	}
}

//lean:heap
type counter struct{ n int }

func (c *counter) more() bool { c.n++; return c.n < 50 }

// The condition changes the bound.
func CondChanges(c *counter) {
	for i := 0; i < c.n && c.more(); i++ {
	}
}

type owner struct{ c *counter }

// The node is in a field.
func CondChangesField(o owner) {
	for i := 0; i < o.c.n && o.c.more(); i++ {
	}
}
