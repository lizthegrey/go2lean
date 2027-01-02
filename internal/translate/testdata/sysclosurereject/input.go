package sysclosurereject

//lean:system
func Rebind() {
	f := func() {}
	f = func() { panic(1) }
	f()
}

//lean:system
func Alias() {
	f := func() {}
	g := f
	g()
}

//lean:system
func Spawn() {
	f := func() {}
	go f()
}

//lean:system
func Deferred() {
	f := func() {}
	defer f()
}

//lean:system
func Pointer() {
	a, b := 1, 2
	p := &a
	f := func() { *p = 3 }
	p = &b
	f()
}

func invoke(cb func()) { cb() }

//lean:system
func Escape() {
	x := 0
	f := func() { x++ }
	invoke(f)
	f()
}

//lean:system
func Parameter() {
	f := func(n int) { panic(n) }
	f(1)
}

//lean:system
func Result() {
	f := func() int { return 1 }
	f()
}
