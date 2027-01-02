// Package input has functions of fmt with a constant whose type has methods, in
// a concurrent program: fmt can call one of them, and the method can wait
// forever (issue #1407).
package input

import (
	"fmt"
	"time"
)

type value int

func (value) String() string { select {} }

type format int

func (format) Format(fmt.State, rune) { select {} }

type failure int

func (failure) Error() string { select {} }

type source int

func (source) GoString() string { select {} }

type name string

func (name) String() string { select {} }

type flag bool

func (flag) String() string { select {} }

type ratio float64

func (ratio) String() string { select {} }

// fmt cannot call the method of a pointer here, and the rule for a variable
// rejects it too.
type pointer int

func (*pointer) String() string { select {} }

type unit[T any] int

func (unit[T]) String() string { select {} }

type other = value

const (
	one   value = 1
	first value = iota
)

//lean:system
func Println() {
	fmt.Println(value(1))
	fmt.Println(format(1))
	fmt.Println(failure(1))
	fmt.Println(source(1))
	fmt.Println(name("a"))
	fmt.Println(flag(true))
	fmt.Println(ratio(1.5))
	fmt.Println(pointer(1))
	fmt.Println(unit[string](1))
	fmt.Println(other(1))
	fmt.Println(time.Second)
}

//lean:system
func Forms() {
	fmt.Println(one, first)
	fmt.Println(value(1) + 2)
	fmt.Println(-one)
	fmt.Println((one))
	fmt.Println("a", 1, one)
	const local value = 3
	fmt.Println(local)
	fmt.Println(any(one))
	fmt.Println(fmt.Stringer(one))
	fmt.Println([]value{1}, [1]value{1}, map[int]value{1: 1})
	fmt.Println(struct{ v value }{1})
}

//lean:system
func Calls() {
	fmt.Print(one)
	fmt.Printf("%v", one)
	fmt.Printf("%s", one)
	fmt.Printf("%d", one)
	fmt.Printf("%d", format(1))
	fmt.Printf("%#v", source(1))
	s := fmt.Sprintf("%v", one)
	s = fmt.Sprint(one)
	s = fmt.Sprintln(one)
	err := fmt.Errorf("%v", one)
	if s == "" || err == nil {
		return
	}
}

//lean:system
func Later() {
	defer fmt.Println(one)
	go fmt.Println(one)
	go func() { fmt.Println(one) }()
}

func show(v any) { fmt.Println(v) }

//lean:system
func Helper() {
	show(one)
}
