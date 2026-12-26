// Package advanceparamreject has parameters that a function cannot advance: the
// memory of the parameter is written, kept or given back, or has another name.
package advanceparamreject

type T struct{ buf, tail []byte }

func (t *T) Write(a []byte) {
	t.buf[0] = 1
	a = a[1:]
	a[0] = 5
}

func (t *T) Return(a []byte) []byte {
	t.buf[0] = 1
	a = a[1:]
	return a
}

func (t *T) Keep(a []byte) {
	t.buf[0] = 1
	a = a[1:]
	t.tail = a
}

func (t *T) Append(a []byte) {
	t.buf[0] = 1
	a = a[:1]
	b := append(a, 7)
	t.buf[1] = b[0]
}

func (t *T) Alias(a []byte) byte {
	q := a
	t.buf[0] = 1
	a = a[1:]
	return q[0]
}

func (t *T) Other(a []byte) byte {
	t.buf[0] = 1
	a = t.buf[1:]
	t.buf[1] = 7
	return a[0]
}

func (t *T) Closure(a []byte) byte {
	t.buf[0] = 1
	f := func() byte { return a[0] }
	a = a[1:]
	return f()
}

func (t *T) Nested(a [][]byte) {
	t.buf[0] = 1
	a = a[1:]
	a[0][0] = 5
}
