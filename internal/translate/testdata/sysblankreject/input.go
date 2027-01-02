// Package sysblankreject compares structs with a blank field in concurrent
// programs. Go does not compare the field, and the model has it (issue #1141).
package sysblankreject

type pt struct {
	x int
	_ int
}

type box struct {
	n int
	p pt
}

func mk(n int) pt { return pt{1, n} }

//lean:system
func Equal() {
	a, b := pt{1, 2}, pt{1, 3}
	if a == b {
		panic("equal")
	}
}

//lean:system
func NotEqual() {
	a, b := mk(2), mk(3)
	if a != b {
		return
	}
	panic("equal")
}

//lean:system
func Inside() {
	a, b := box{1, mk(2)}, box{1, mk(3)}
	if a == b {
		panic("equal")
	}
}

//lean:system
func Array() {
	a, b := [1]pt{mk(2)}, [1]pt{mk(3)}
	if a == b {
		panic("equal")
	}
}

//lean:system
func Switch() {
	c := make(chan pt, 2)
	c <- mk(2)
	c <- mk(3)
	a := <-c
	switch <-c {
	case a:
		panic("equal")
	}
}

//lean:system
func Unnamed() {
	a, b := struct{ _, x int }{2, 1}, struct{ _, x int }{3, 1}
	if a == b {
		panic("equal")
	}
}

//lean:system
//lean:always a == b
func Always() {
	a, b := mk(2), mk(2)
	c := make(chan pt, 1)
	c <- a
	b = <-c
	_ = b
}
