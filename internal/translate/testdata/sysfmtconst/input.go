// Package input has functions of fmt with constants whose types have no
// methods, in a concurrent program (issue #1407).
package input

import (
	"fmt"
	"strings"
)

type count int

type name string

type flag bool

type ratio float64

// loud has a method, and its values go only where nothing calls it.
type loud string

func (loud) String() string { select {} }

const (
	untyped       = 1
	typed   count = 2
)

//lean:system
func Prints() {
	fmt.Println()
	fmt.Println(nil)
	fmt.Println(1, "a", true, 1.5, 'a', 1i)
	fmt.Println(untyped, typed, typed+2, -typed)
	fmt.Println(name("a"), name("a")+"b", flag(true), ratio(1.5), float64(2))
	fmt.Printf("%v %d %s %#v\n", typed, typed, name("a"), typed)
	fmt.Print(typed)
	defer fmt.Println(typed)
}

//lean:system
func Texts() {
	s := fmt.Sprintf("%v", typed) + fmt.Sprint(name("a"), nil) + fmt.Sprintln(ratio(1.5))
	if err := fmt.Errorf("%v: %w", typed, nil); err == nil {
		return
	}
	// The conversion calls no method.
	s = strings.ToLower(string(loud("A"))) + fmt.Sprint(string(loud("A")))
	fmt.Println(s)
}

//lean:system
func Variable() {
	n := typed
	fmt.Println(n, typed)
}
