package maporder

import (
	"maps"
	"slices"
)

// Each run of a loop over a map has an order of its own (issue #1578), so the
// order is an input, and so is each call that shows it.

//lean:ensures len(m) == 0 || has(m, result)
func First(m map[int]int) int {
	//lean:invariant true
	for k := range m {
		return k
	}
	return 0
}

// Go can give false: the two calls of First have two orders.
func Same(m map[int]int) bool { return First(m) == First(m) }

// One loop, two runs.
func Twice(m map[int]int) (last int) {
	for range 2 {
		for k := range m {
			last = k
		}
	}
	return last
}

func Collected(m map[int]int) []int { return slices.Collect(maps.Keys(m)) }

func ByValue(m map[string]int) []int {
	return slices.SortedFunc(maps.Values(m), func(a, b int) int { return a/10 - b/10 })
}

func ByValueStable(m map[string]int) []int {
	return slices.SortedStableFunc(maps.Values(m), func(a, b int) int { return a/10 - b/10 })
}

func EqualBy(m, n map[int]int) bool {
	return maps.EqualFunc(m, n, func(a, b int) bool { return a == -b })
}

func Prune(m map[int]int) {
	maps.DeleteFunc(m, func(k, v int) bool { return v < 0 })
}

// No input: the result is the same for each order, or there is no map.

func Sorted(m map[int]int) []int { return slices.Sorted(maps.Keys(m)) }

func SortedValues(m map[int]int) []int { return slices.Sorted(maps.Values(m)) }

func Copied(a []int) []int { return slices.Collect(slices.Values(a)) }

func CopiedBy(a []int) []int {
	return slices.SortedFunc(slices.Values(a), func(a, b int) int { return a - b })
}

// The loop over the sorted keys can be where the model reads no input.
func InLiteral(m map[int]int) int {
	f := func() int {
		n := 0
		for _, k := range slices.Sorted(maps.Keys(m)) {
			n = k
		}
		return n
	}
	return f()
}

type Box struct {
	M    map[int]int
	Last int
}

//lean:heap
type Node struct {
	M    map[int]int
	Last int
}

//lean:requires n != nil
func (n *Node) Run() {
	for k := range n.M {
		n.Last = k
	}
}

//lean:requires b != nil
func (b *Box) Run() {
	last := 0
	for k := range b.M {
		last = k
	}
	b.Last = last
}

// The init functions run in one world, from an unknown tick.

var codes = map[string]int{"a": 1, "b": 2}

var byCode = map[int]string{}

var sum int

var keys []string

func init() {
	for k, v := range codes {
		byCode[v] = k
		sum += v
	}
}

func init() { sum++ }

func init() { keys = slices.Collect(maps.Keys(codes)) }

//lean:ensures true
func Table(i int) string { return byCode[i] + keys[0] }

//lean:ensures true
func Total() int { return sum }
