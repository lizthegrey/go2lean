package sysdefertextreject

import (
	"fmt"
	"strings"
)

type graph struct{ M map[string][]string }

//lean:system
func Slice() {
	d := &graph{M: map[string][]string{"a": {"b", "c"}}}
	defer fmt.Errorf("%s %v", "x", d.M["a"])
	go func() { d.M["a"][1] = "x" }()
}

//lean:system
func Map() {
	d := &graph{M: map[string][]string{"a": {"b", "c"}}}
	defer fmt.Println(d.M)
	go func() { d.M["a"][1] = "x" }()
}

//lean:system
func Nested() {
	var a [1]graph
	defer fmt.Printf("%v", a)
}

//lean:system
func Join() {
	x := []string{"a", "b"}
	defer strings.Join(x, ",")
}
