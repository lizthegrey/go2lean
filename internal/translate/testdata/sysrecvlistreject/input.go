package sysrecvlistreject

// Two goroutines receive from one channel with a buffer, and a list hides that
// (issue #1348). The value of the receive in main shows that the other goroutine
// has received before it, and Go does not order the two.

type pair struct{ a, b chan int }

func second(p pair, x *int, done chan<- int) {
	*x = 1
	<-p.b
	done <- 1
}

func from(ch <-chan int, x *int, done chan<- int) {
	*x = 1
	<-ch
	done <- 1
}

// Both receive from p.b.
//
//lean:system
func SameField() {
	x := 0
	done := make(chan int)
	a, b := make(chan int, 2), make(chan int, 2)
	a <- 1
	a <- 2
	b <- 1
	p := pair{b, a}
	go second(p, &x, done)
	v := <-p.b
	if v == 2 {
		x = 2
	}
	<-done
}

// The field is the channel of the variable.
//
//lean:system
func FieldAndVariable() {
	x := 0
	done := make(chan int)
	a, b := make(chan int, 2), make(chan int, 2)
	a <- 1
	a <- 2
	b <- 1
	p := pair{b, a}
	go second(p, &x, done)
	v := <-a
	if v == 2 {
		x = 2
	}
	<-done
}

// Two fields with one channel.
//
//lean:system
func TwoFields() {
	x := 0
	done := make(chan int)
	a, b := make(chan int, 2), make(chan int, 2)
	a <- 1
	a <- 2
	b <- 1
	p := pair{a, a}
	go second(p, &x, done)
	v := <-p.a
	if v == 2 {
		x = 2
	}
	<-done
}

// The variable gets another struct.
//
//lean:system
func NewStruct() {
	x := 0
	done := make(chan int)
	a, b := make(chan int, 2), make(chan int, 2)
	a <- 1
	a <- 2
	b <- 1
	p := pair{a, b}
	p = pair{b, a}
	go second(p, &x, done)
	v := <-a
	if v == 2 {
		x = 2
	}
	<-done
}

// The program changes the field.
//
//lean:system
func ChangedField() {
	x := 0
	done := make(chan int)
	a, b := make(chan int, 2), make(chan int, 2)
	a <- 1
	a <- 2
	b <- 1
	p := pair{a, b}
	p.b = a
	go second(p, &x, done)
	v := <-a
	if v == 2 {
		x = 2
	}
	<-done
}

// An element with a constant index.
//
//lean:system
func Element() {
	x := 0
	done := make(chan int)
	a, b := make(chan int, 2), make(chan int, 2)
	a <- 1
	a <- 2
	b <- 1
	cs := []chan int{b, a}
	go from(cs[1], &x, done)
	v := <-a
	if v == 2 {
		x = 2
	}
	<-done
}

// An index that is not a constant.
//
//lean:system
func VariableIndex() {
	x := 0
	done := make(chan int)
	a, b := make(chan int, 2), make(chan int, 2)
	a <- 1
	a <- 2
	b <- 1
	cs := []chan int{b, a}
	i := 1
	go from(cs[i], &x, done)
	v := <-a
	if v == 2 {
		x = 2
	}
	<-done
}

// The program changes the element.
//
//lean:system
func ChangedElement() {
	x := 0
	done := make(chan int)
	a, b := make(chan int, 2), make(chan int, 2)
	a <- 1
	a <- 2
	b <- 1
	cs := []chan int{b, b}
	cs[1] = a
	go from(cs[1], &x, done)
	v := <-a
	if v == 2 {
		x = 2
	}
	<-done
}

// An append gives another list.
//
//lean:system
func Append() {
	x := 0
	done := make(chan int)
	a, b := make(chan int, 2), make(chan int, 2)
	a <- 1
	a <- 2
	b <- 1
	cs := []chan int{b}
	cs = append(cs, a)
	go from(cs[1], &x, done)
	v := <-a
	if v == 2 {
		x = 2
	}
	<-done
}

// A part of the list has other indexes.
//
//lean:system
func Part() {
	x := 0
	done := make(chan int)
	a, b := make(chan int, 2), make(chan int, 2)
	a <- 1
	a <- 2
	b <- 1
	cs := []chan int{b, a}
	go from(cs[1:][0], &x, done)
	v := <-a
	if v == 2 {
		x = 2
	}
	<-done
}

// A list in a list.
//
//lean:system
func Nested() {
	x := 0
	done := make(chan int)
	a, b := make(chan int, 2), make(chan int, 2)
	a <- 1
	a <- 2
	b <- 1
	ps := []pair{{b, b}, {b, a}}
	go from(ps[1].b, &x, done)
	v := <-a
	if v == 2 {
		x = 2
	}
	<-done
}

// One of two lists.
//
//lean:system
func Branch() {
	x := 0
	done := make(chan int)
	a, b := make(chan int, 2), make(chan int, 2)
	a <- 1
	a <- 2
	b <- 1
	p := pair{b, b}
	if x == 0 {
		p = pair{a, a}
	}
	go second(p, &x, done)
	v := <-a
	if v == 2 {
		x = 2
	}
	<-done
}

// An entry of a map.
//
//lean:system
func Map() {
	x := 0
	done := make(chan int)
	a, b := make(chan int, 2), make(chan int, 2)
	a <- 1
	a <- 2
	b <- 1
	m := map[int]chan int{0: b, 1: a}
	go from(m[1], &x, done)
	v := <-a
	if v == 2 {
		x = 2
	}
	<-done
}

func one(c chan int) []chan int { return []chan int{c} }

func first(cs []chan int, x *int, done chan<- int) {
	*x = 1
	<-cs[0]
	done <- 1
}

// An append to a list that the search does not know.
//
//lean:system
func AppendToResult() {
	x := 0
	done := make(chan int)
	a, b := make(chan int, 2), make(chan int, 2)
	a <- 1
	a <- 2
	go first(append(one(a), b), &x, done)
	v := <-a
	if v == 2 {
		x = 2
	}
	<-done
}
