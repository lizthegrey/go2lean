// Package input has a concurrent program that builds text (issue #1229).
package input

import (
	"context"
	"errors"
	"fmt"
	"strings"
)

//lean:system
func Texts() {
	n, name := 1, "a"
	s := fmt.Sprintf("%s-%d", name, n) + "x"
	if s == name {
		return
	}
	err := errors.New(s)
	if err != nil && strings.HasPrefix(s, "a") {
		fmt.Println(n, err)
	}
}

// The arguments are computed: a read of shared memory, and an index that can
// be out of range. A built error can be context.Canceled with %w.
//
//lean:system
func Arguments() {
	c := 1
	done := make(chan int, 1)
	go func() {
		c = 2
		done <- 1
	}()
	<-done
	xs := []int{1}
	i := 0
	fmt.Println(c, xs[i])
	if err := fmt.Errorf("%w", context.Canceled); errors.Is(err, context.Canceled) {
		return
	}
}

// The model does not compute the argument of panic, so this program builds no
// text, and its map and its structs are accepted.
//
//lean:system
//lean:always s != "b"
func OnlyPanic() {
	s := "a"
	m := map[string]int{s: 1}
	p, q := pair{s, 1}, pair{"b", 1}
	if m["a"] != 1 || p == q {
		panic(fmt.Sprintf("bad %d", m["a"]) + s)
	}
}

type pair struct {
	name string
	n    int
}

//lean:system
func NilMaps() {
	var m map[int]string
	if m == nil || nil == m {
		m = map[int]string{1: fmt.Sprint(1)}
	}
	_ = m
}
