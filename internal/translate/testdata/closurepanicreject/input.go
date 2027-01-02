// Package closurepanicreject has function values that panic with memory of the code around
// them. A //lean:trusted function can recover the memory and write it, and the model gives
// the function value a copy (issue #1374).
package closurepanicreject

//lean:trusted
func set(f func()) {
	defer func() { recover().([]byte)[0] = 7 }()
	f()
}

type hook struct{ f func() }

//lean:trusted
func setField(h hook) { set(h.f) }

// Captured gives 7 in Go.
//
//lean:ensures r == 0
func Captured() (r byte) {
	b := []byte{0}
	set(func() { panic(b) })
	return b[0]
}

// Part panics with a part of the slice.
//
//lean:ensures r == 0
func Part() (r byte) {
	b := []byte{0}
	set(func() {
		c := b[:1]
		panic(c)
	})
	return b[0]
}

//lean:may_panic
func bang(b []byte) { panic(b) }

// Called panics in a function that the literal calls.
//
//lean:ensures r == 0
func Called() (r byte) {
	b := []byte{0}
	set(func() { bang(b) })
	return b[0]
}

type box struct{ b []byte }

//lean:may_panic
func (x box) bang() { panic(x.b) }

// Method uses a method value.
//
//lean:ensures r == 0
func Method() (r byte) {
	x := box{[]byte{0}}
	set(x.bang)
	return x.b[0]
}

// Field has the literal in a struct.
//
//lean:ensures r == 0
func Field() (r byte) {
	b := []byte{0}
	setField(hook{func() { panic(b) }})
	return b[0]
}

//lean:may_panic
func call(f func([]byte), b []byte) {
	if f != nil {
		f(b)
	}
}

// Given gives the memory to a function value that panics with its argument.
//
//lean:ensures r == 0
func Given() (r byte) {
	b := []byte{0}
	set(func() { call(bang, b) })
	return b[0]
}

// GivenLiteral is Given with a literal.
//
//lean:ensures r == 0
func GivenLiteral() (r byte) {
	b := []byte{0}
	set(func() { call(func(c []byte) { panic(c) }, b) })
	return b[0]
}

//lean:trusted
func setResult(f func()) {
	defer func() { recover().(func() []byte)()[0] = 7 }()
	f()
}

// Function panics with a function that gives the memory.
//
//lean:ensures r == 0
func Function() (r byte) {
	b := []byte{0}
	setResult(func() { panic(func() []byte { return b }) })
	return b[0]
}

type table struct{ get func() []byte }

// FunctionInStruct is Function with a struct.
//
//lean:ensures r == 0
func FunctionInStruct() (r byte) {
	b := []byte{0}
	setResult(func() { panic(table{func() []byte { return b }}) })
	return b[0]
}

//lean:trusted
func setTakes(f func()) {
	defer func() { recover().(func(func([]byte)))(func(b []byte) { b[0] = 7 }) }()
	f()
}

// FunctionTakes panics with a function that gives the memory to its argument.
//
//lean:ensures r == 0
func FunctionTakes() (r byte) {
	b := []byte{0}
	setTakes(func() { panic(func(k func([]byte)) { k(b) }) })
	return b[0]
}

// FunctionVariable is FunctionTakes with a local variable.
//
//lean:ensures r == 0
func FunctionVariable() (r byte) {
	b := []byte{0}
	k := func(k func([]byte)) { k(b) }
	setTakes(func() { panic(k) })
	return b[0]
}
