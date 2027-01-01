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
