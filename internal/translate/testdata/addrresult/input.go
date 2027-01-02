// Package addrresult has results with the address of a place of a parameter in a new value
// (issue #1566): &Part{conf: &b.conf}. The callers know what the result shares with the argument.
package addrresult

type Conf struct {
	x    int
	tags []int
}

type Builder struct {
	conf  Conf
	confs []Conf
	arr   [2]Conf
	k     int
}

type Part struct {
	parent *Builder
	conf   *Conf
	n      *int
	next   *Part
}

func New(n int) *Builder {
	return &Builder{
		conf:  Conf{x: n, tags: []int{n, 1}},
		confs: []Conf{{x: 2}, {x: n + 1}},
		arr:   [2]Conf{{x: 7}, {x: n}},
		k:     n,
	}
}

func (b *Builder) Part() *Part { return &Part{parent: b, conf: &b.conf} }

func (b *Builder) Conf() *Part { return &Part{conf: &b.conf} }

func (b *Builder) At(i int) *Part { return &Part{conf: &b.confs[i], n: &b.k} }

func (b *Builder) Both() *Part {
	b.k++
	return &Part{conf: &b.conf, next: &Part{conf: &b.arr[1]}}
}

func (b *Builder) All() []*Conf { return []*Conf{&b.conf, &b.confs[1], &b.arr[0]} }

func (b *Builder) Counts() (*Part, [2]*int) {
	return &Part{n: &b.k}, [2]*int{&b.conf.x, &b.conf.tags[0]}
}

func Local(n int) *Part {
	b := Builder{conf: Conf{x: n}, k: 4}
	b.conf.x++
	return &Part{parent: &b, n: &b.k}
}

func Value(b Builder) *Part { return &Part{conf: &b.conf} }

// Each of these reads through one name, or writes after the last use of the other.

func Read(n int) (int, int) {
	b := New(n)
	p := b.Part()
	return p.conf.x + p.parent.conf.x, b.conf.x
}

func Index(n int8, i int) int {
	p := New(int(n)).At(i)
	return p.conf.x + *p.n
}

func WriteLast(n int) int {
	b := New(n)
	p := b.At(1)
	p.conf.x = 40
	*p.n = 2
	return p.conf.x + *p.n
}

func WriteOther(n int) (int, int) {
	b := New(n)
	p := b.Conf()
	b.k = 50
	return p.conf.x, b.k
}

func Chain(n int) int {
	b := New(n)
	p := b.Both()
	return p.conf.x + p.next.conf.x
}

func Sum(n int) int {
	s := 0
	for _, c := range New(n).All() {
		s += c.x
	}
	return s
}

func Counted(n int) int {
	p, q := New(n).Counts()
	return *p.n + *q[0] + *q[1]
}

func Locals(n int) int {
	p := Local(n)
	return p.parent.conf.x + *p.n
}

func Values(n int) (int, int) {
	b := New(n)
	p := Value(*b)
	p.conf.x = 9
	return p.conf.x, b.conf.x
}

func Nil(k int) int {
	var b *Builder
	if k > 3 {
		b = New(k)
	}
	return b.Part().conf.x
}
