// Chains of calls that give back their receiver (issue #1973): go2lean refuses them, and it must end.
package callchain

type Plan struct {
	steps []func() int
	names []string
	ids   [][]int
	tags  map[string]int
	prev  *Plan
}

func New() *Plan { return &Plan{tags: map[string]int{}} }

func (p *Plan) Step(f func() int) *Plan {
	p.steps = append(p.steps, f)
	return p
}

func (p *Plan) Tag(s string) *Plan {
	p.names = append(p.names, s)
	p.tags[s]++
	return p
}

func (p *Plan) IDs(xs ...int) *Plan {
	p.ids = append(p.ids, append([]int(nil), xs...))
	return p
}

func (p *Plan) Keep(xs []int) *Plan {
	p.ids = append(p.ids, xs)
	return p
}

func Use() int {
	f := func() int { return 1 }
	p := New().
		Step(f).Tag("a").
		Step(f).Tag("b").IDs(1, 2).
		Step(f).IDs(3).Tag("c").
		Step(f).Tag("d").IDs(4, 5).
		Step(f).Tag("e").
		Step(f)
	return len(p.steps) + p.ids[0][1]
}

func Shares() int {
	xs := []int{1, 2}
	p := New().Keep(xs).Tag("a").IDs(1).Tag("b").Keep(nil).Tag("c")
	xs[0] = 7
	return p.ids[0][0]
}

func Shares2() int {
	xs := []int{1, 2}
	p := New().Keep(xs).Tag("a").IDs(1).Keep(xs).Tag("b").IDs(2).Tag("c")
	p.ids[0][0] = 7
	return p.ids[2][0]
}

// The chain of the issue: a step has more than one name in a Chain, so each call finds the
// function f at more places of it.

type step struct {
	run  func() error
	tags map[string]int
	opts []int
	prev *int
}

type Chain struct {
	steps []step
	last  *step
	tags  map[string]int
}

func NewChain() *Chain { return &Chain{} }

func (c *Chain) Add(f func() error) *Chain {
	c.steps = append(c.steps, step{run: f})
	c.last = &c.steps[len(c.steps)-1]
	return c
}

func (c *Chain) Count(s string) *Chain {
	c.tags[s]++
	return c
}

func (c *Chain) Opt(xs ...int) *Chain {
	c.last.opts = append(c.last.opts, xs...)
	return c
}

func Long() int {
	f := func() error { return nil }
	c := NewChain().
		Add(f).Count("a").Opt(1, 2).
		Add(f).Count("a").Opt(1, 2).
		Add(f).Count("a").Opt(1, 2).
		Add(f).Count("a").Opt(1, 2).
		Add(f).Count("a").Opt(1, 2).
		Add(f).Count("a").Opt(1, 2).
		Add(f).Count("a").Opt(1, 2).
		Add(f).Count("a").Opt(1, 2).
		Add(f).Count("a").Opt(1, 2).
		Add(f).Count("a").Opt(1, 2).
		Add(f).Count("a").Opt(1, 2).
		Add(f).Count("a").Opt(1, 2)
	return len(c.steps)
}
