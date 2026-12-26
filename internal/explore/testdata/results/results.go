// Package results has functions with named results. A named result starts with
// its zero value (issue #1128): each program panics if a value is not the one
// of Go.
package results

import "github.com/kitproj/go2lean/internal/explore/testdata/results/lib"

type point struct {
	x, y int
	name string
}

func noChan() (c chan int) { return }

func structValue() (p point) {
	p.y = 5
	return
}

func nested() (a [2]point, m map[string]int, s []int, ok bool) {
	a[1].x = 3
	s = append(s, 7)
	return
}

//lean:system
func ZeroOK() {
	first := make(chan int, 1)
	first <- 1
	c := noChan()
	if c != nil {
		panic("a channel")
	}
	p := structValue()
	if p.x != 0 || p.y != 5 || p.name != "" {
		panic("a struct")
	}
	a, m, s, ok := nested()
	if a[0].x != 0 || a[1].x != 3 || a[1].name != "" || m != nil || len(s) != 1 || s[0] != 7 || ok {
		panic("the others")
	}
}

// A receive from a nil channel waits forever.
//
//lean:system
func NilResultDeadlock() {
	first := make(chan int, 1)
	first <- 1
	c := noChan()
	<-c
}

type pt struct{ x, y int }

func blankChan() (_ chan int, ok bool) { return }

func blankOnlyChan() (_ chan int) { return }

func blankStruct() (_ pt, ok bool) { return }

func blankArray() (_ [2]int, ok bool) { return }

func blankTwo() (_ map[string]int, _ chan int) { return }

func blankAndNamed() (_ pt, p pt) {
	p.x = 1
	return
}

func blankOrNot(c chan int, n int) (_ chan int, k int) {
	if n > 0 {
		return c, n
	}
	return
}

func afterFirst() (p pt, a [2]pt, c chan int) {
	a[1].y = 2
	return
}

func fromLib() (o lib.P, a lib.Arr, c lib.C) { return }

func sameRef(p, q lib.Ref) (same bool) {
	same = p == q
	return
}

// A return with no values gives the zero value of a result that is _.
//
//lean:system
func BlankOK() {
	first := make(chan int, 1)
	first <- 1
	p, ok := blankStruct()
	var q pt
	if p != q || ok {
		panic("a struct is not zero")
	}
	p.y = 5
	if p.x != 0 || p.y != 5 {
		panic("a write of a field")
	}
	a, _ := blankArray()
	a[1] = 4
	if a[0] != 0 || a[1] != 4 {
		panic("a write of an element")
	}
	m, c := blankTwo()
	if m != nil || c != nil {
		panic("a map or a channel")
	}
	x, y := blankAndNamed()
	ch := make(chan pt, 2)
	ch <- x
	ch <- y
	x = <-ch
	y = <-ch
	if x.x != 0 || x.y != 0 || y.x != 1 || y.y != 0 {
		panic("structs from a channel")
	}
	d, n := blankOrNot(first, 2)
	if d != first || n != 2 {
		panic("a return with values")
	}
	d, n = blankOrNot(first, 0)
	if d != nil || n != 0 {
		panic("a return with no values")
	}
}

// Each result has its zero value, and not only the first one.
//
//lean:system
func EachResultOK() {
	first := make(chan int, 1)
	first <- 1
	p, a, c := afterFirst()
	if p.x != 0 || p.y != 0 || a[0].x != 0 || a[1].x != 0 || a[1].y != 2 {
		panic("a struct or an array")
	}
	if c != nil {
		panic("a channel")
	}
	o, b, d := fromLib()
	o.X = 1
	b[1] = 2
	if o.X != 1 || o.Y != 0 || b[0] != 0 || b[1] != 2 || d != nil {
		panic("the types of another package")
	}
}

// A variable can have the type of a pointer with another name.
//
//lean:system
func AliasOK() {
	n, m := 0, 0
	same := sameRef(&n, &n)
	other := sameRef(&n, &m)
	if !same || other {
		panic("pointers")
	}
}

func noNames(any, int) int { return 2 }

// A parameter with no name can have a type with no model: nothing reads it.
//
//lean:system
func NoNamesOK() {
	n := noNames(1, 1)
	if n != 2 {
		panic("the result")
	}
}

//lean:system
func BlankNilPanic() {
	first := make(chan int, 1)
	first <- 1
	c, _ := blankChan()
	if c == nil {
		panic("nil")
	}
}

//lean:system
func BlankEqualPanic() {
	p, _ := blankStruct()
	p.y = 5
	if p.y == 5 {
		panic("written")
	}
}

//lean:system
func BlankDeadlock() {
	first := make(chan int, 1)
	first <- 1
	c := blankOnlyChan()
	<-c
}
