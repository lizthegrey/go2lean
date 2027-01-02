package maporderreject

import (
	"maps"
	"slices"
	"time"
)

// The order of a map is an input (issue #1578): an error where the model reads
// none.

//lean:ensures true
func InLiteral(m map[int]int) int {
	f := func() int {
		for k := range m {
			return k
		}
		return 0
	}
	return f()
}

//lean:ensures true
func CollectInLiteral(m map[int]int) int {
	f := func() int { return len(slices.Collect(maps.Keys(m))) }
	return f()
}

//lean:ensures true
func EqualInLiteral(m map[int]int) bool {
	f := func() bool { return maps.EqualFunc(m, m, func(a, b int) bool { return a == b }) }
	return f()
}

var table = map[string]int{"a": 1, "b": 2}

var names string

// An init function can go over a map, and not in a function literal.
func init() {
	f := func() string {
		for k := range table {
			return k
		}
		return ""
	}
	names = f()
}

// The clock is no order of a map: an error, also with a loop over one.
var year int

func init() {
	for _, v := range table {
		year += v
	}
	year += time.Now().Year()
}

// The comparison with nil is an input too.
var isNil bool

func init() {
	for range table {
	}
	var b []int
	b = append(b, make([]int, len(table)-2)...)
	isNil = b[:0] == nil
}

//lean:ensures true
func Names() string { return names }

//lean:ensures true
func Year() int { return year }

//lean:ensures true
func IsNil() bool { return isNil }

type E struct{ X int }

func (e E) Error() string {
	for k := range table {
		return k
	}
	return ""
}

//lean:ensures true
func Make() error { return E{1} }

func first(m map[int]int) int {
	for k := range m {
		return k
	}
	return 0
}

//lean:ensures true
func AsValue(m map[int]int) int {
	f := first
	return f(m)
}

//lean:ensures true
//lean:decreases n
func Down(m map[int]int, n uint8) int {
	if n == 0 {
		return 0
	}
	for k := range m {
		return k + Down(m, n-1)
	}
	return 0
}
