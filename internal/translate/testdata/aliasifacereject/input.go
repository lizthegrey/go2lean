package aliasifacereject

type N struct {
	n    byte
	next *N
}

func (n *N) M() int { return 1 }

type I interface{ M() int }

type E struct{ n byte }

func (*E) Error() string { return "e" }

type T struct {
	n byte
	e *E
}

// Any: i holds a nil *N, so it is not nil. The place p.next is (issue #1436).
func Any() (r byte) {
	p := &N{}
	p.n = 2
	var i any = p.next
	if i != nil {
		r = 1
	}
	return
}

// Iface: the same with an interface of the package.
func Iface() bool {
	p := &N{}
	p.n = 2
	var i I = p.next
	return i != nil
}

// Err: the same with an error.
func Err() bool {
	p := &T{}
	p.n = 2
	var err error = p.e
	return err != nil
}
