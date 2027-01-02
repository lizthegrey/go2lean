// Package addrresultreject has results with the address of a place that the model would copy at
// the wrong time, and callers that write memory with two names (issue #1566).
package addrresultreject

type Conf struct{ x int }

type Builder struct {
	conf  Conf
	confs []Conf
	k     int
}

type Part struct {
	parent *Builder
	conf   *Conf
	n      int
}

func (b *Builder) Part() *Part { return &Part{parent: b, conf: &b.conf} }

func (p *Part) Set(k int) { p.conf.x = k }

func (b *Builder) inc() int {
	b.conf.x++
	return b.conf.x
}

var shared Builder

// Each of these has an error in the return.

func Defer(b *Builder) *Part {
	defer func() { b.conf.x = 3 }()
	return &Part{conf: &b.conf}
}

func Lit(b *Builder) func() *Part {
	return func() *Part { return &Part{conf: &b.conf} }
}

func Call(b *Builder) *Part { return &Part{conf: &b.conf, n: b.inc()} }

func Global() *Part { return &Part{conf: &shared.conf} }

func Elem(confs []Conf) *Part { return &Part{conf: &confs[0]} }

func Any(b *Builder) any { return Part{conf: &b.conf} }

func Index(b *Builder) *Part { return &Part{conf: &b.confs[b.inc()]} }

func Captured(b *Builder) (*Part, func() int) {
	return &Part{conf: &b.conf}, func() int { return b.conf.x }
}

func Before(b *Builder) *Part {
	p := &Part{conf: &b.conf}
	b.conf.x = 5
	return p
}

// The callers: one name writes, and the other is read after it.

func Write1(b *Builder) int {
	p := b.Part()
	p.conf.x = 3
	return b.conf.x
}

func Write2(b *Builder) int {
	p := b.Part()
	b.conf.x = 3
	return p.conf.x
}

func Write3(b *Builder) int {
	p := b.Part()
	p.Set(3)
	return b.conf.x
}

func Write4(b *Builder) int {
	p := b.Part()
	p.conf.x = 3
	return p.parent.conf.x
}

func Write5(b *Builder) int {
	p := b.Part()
	*b = Builder{}
	return p.conf.x
}

func twice(b *Builder) []*Conf { return []*Conf{&b.conf, &b.conf} }

func Write6(b *Builder) int {
	c := twice(b)
	c[0].x = 9
	return c[1].x
}
