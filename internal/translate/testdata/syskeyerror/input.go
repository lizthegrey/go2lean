package syskeyerror

import "fmt"

//lean:system
func Run() {
	m := map[string]int{"a": 1}
	err := fmt.Errorf("missing %q", "b")
	if err == nil || m["a"] != 1 {
		panic(1)
	}
}
