// Command ok has start-up code that ends and cannot panic.
package main

import (
	"fmt"
	"strings"

	_ "example.com/sysstartup/oklib"
)

var (
	name  = strings.ToUpper("ok")
	title = fmt.Sprintf("%s %d", name, double(2))
	names = map[string]int{"a": 1}
	ch    = make(chan int, 1)
	later = func() { select {} }
	total int
	nums  = append([]int{1}, 2, 3)
	table = make([]string, 16)
)

func double(n int) int { return 2 * n }

func init() {
	for i := 0; i < 10; i++ {
		total += i
	}
	if len(names) > 0 {
		total = double(total)
	}
}

// main does nothing.
//
//lean:system
func main() {}
