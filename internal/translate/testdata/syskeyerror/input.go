package syskeyerror

import (
	"errors"
	"fmt"
	"strings"
)

//lean:system
func Run() {
	m := map[string]int{"a": 1}
	err := fmt.Errorf("missing %q", "b")
	if err == nil || m["a"] != 1 {
		panic(1)
	}
}

//lean:system
func Cycle() {
	m := map[string]int{"a": 1}
	cycle := []string{"a", "b", "a"}
	err := fmt.Errorf("cycle %s", (strings.Join(cycle, " -> ")))
	name := "a"
	if errors.New("missing "+name) == nil || err == nil || m[name] != 1 {
		panic(1)
	}
}
