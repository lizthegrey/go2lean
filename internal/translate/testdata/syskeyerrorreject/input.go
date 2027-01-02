package syskeyerrorreject

import (
	"errors"
	"fmt"
	"strings"
)

//lean:system
func Nested() {
	m := map[string]int{"1": 1}
	_ = fmt.Errorf("n=%d", m[fmt.Sprint(1)])
}

//lean:system
func Predicate() {
	m := map[string]int{"a": 1}
	s := "a"
	_ = strings.Contains("a", s+"")
	_ = m[s]
}

func lookup(k string) int {
	m := map[string]int{"1": 1}
	return m[k]
}

//lean:system
func Hidden() {
	_ = errors.New("failure")
	panic(lookup(fmt.Sprint(1)))
}

//lean:system
func InsideArgument() {
	m := map[string]string{"1": "one"}
	_ = fmt.Errorf("name %s", strings.ToUpper(m[fmt.Sprint(1)]))
}

//lean:system
func AlsoKey() {
	m := map[string]int{"1": 1}
	key := fmt.Sprint(1)
	_ = errors.New(key)
	_ = m[key]
}

func use(key string) error {
	m := map[string]int{"1": 1}
	if m[key] == 0 {
		panic(1)
	}
	return nil
}

//lean:system
func OtherError() {
	_ = use(fmt.Sprint(1))
}

//lean:system
func Alias() {
	children := map[string][]string{"a": {"b", "a"}}
	cycle := children["a"]
	_ = fmt.Errorf("cycle %s", strings.Join(cycle, " -> "))
}

// A string built for the error does not make the other argument
// safe to read at return (issue #1880).
type graph struct{ M map[string][]string }

//lean:system
func Deferred() {
	d := &graph{M: map[string][]string{"a": {"b", "c"}}}
	defer fmt.Errorf("%s %v", strings.ToUpper("x"), d.M["a"])
	go func() { d.M["a"][1] = "x" }()
}
