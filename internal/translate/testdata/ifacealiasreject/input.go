package ifacealiasreject

// A variable of an interface of the package with the address of a local variable
// is no second name of the variable: a call goes through the interface (issue
// #1121).

type C struct{ v int }

func (c *C) hit() { c.v++ }

func (c C) get() int { return c.v }

type Hitter interface{ hit() }

type Getter interface{ get() int }

func Hit() int {
	c := C{}
	var q Hitter = &c
	q.hit()
	return c.v
}

func Get() int {
	c := C{3}
	var q Getter = &c
	c.v = 4
	return q.get()
}
