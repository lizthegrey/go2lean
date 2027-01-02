// Package appendnewreject has appends whose result can share memory (#1566).
package appendnewreject

type K struct{ x int }

type R struct{ s []int }

// Pointers copies pointers: the two slices have the same elements.
func Pointers(d []*K) []*K { return append([]*K{}, d...) }

// Rows copies slices.
func Rows(d [][]int) [][]int { return append([][]int(nil), d...) }

// Structs copies structs with a slice.
func Structs(d []R) []R { return append([]R{}, d...) }

// Maps copies maps.
func Maps(d []map[int]int) int { return len(append([]map[int]int{}, d...)) }

// Param appends to a slice of the caller in an expression.
func Param(d []int) *R { return &R{s: append(d, 1)} }

// Part appends to a part of a slice of the caller.
func Part(d, e []int) *R { return &R{s: append(d[:1], e...)} }

// Call appends to the result of a function.
func Call(d []int) *R { return &R{s: append(id(d), 1)} }

func id(d []int) []int { return d }

type Ints []int

// Conv converts a slice of the caller, which does not copy it.
func Conv(d Ints) *R { return &R{s: append([]int(d), 1)} }
