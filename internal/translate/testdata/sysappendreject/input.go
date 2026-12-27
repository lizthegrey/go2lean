// Package input has an append that can write the elements of a slice with
// another name, in an expression of a concurrent program (issue #1233).
package input

import "slices"

//lean:system
func Main() {
	xs := []int{1, 2}
	n := len(append(xs[:1], 9))
	ys := slices.Clone(append(xs[:1], 9))
	k := append(xs[:1], 9)[0]
	for range append(xs[:1], 9) {
		n++
	}
	if len(append(xs, 9)) > 2 && xs[1] == 9 {
		panic("Go wrote xs[1]")
	}
	_, _, _ = n, ys, k
}

// Accepted: these are not in the errors.
//
//lean:system
func Accepted() {
	xs := []int{1, 2}
	xs = append(xs, 3)
	n := len(append(slices.Clone(xs), 9)) + len(append([]int{1}, 2))
	ys := append(slices.Clone(xs), 4)
	m := map[int][]int{}
	m[1] = append(m[1], n)
	_ = ys
	n += len(append([]int{4, 5}[:1], 9))
	i, w := 0, inner{}
	w.in[i+1] = append(w.in[i+1], 1)
	(w.in)[len(xs)-3] = append(w.in[len(xs)-3], 1)
	w.in[1] = w.in[1][:1]
}

type inner struct{ in [2][]int }

type key struct{ n int }

// The same text on the two sides, and not the same variable or element.
//
//lean:system
func SameText() {
	xs := []int{1, 2}
	{
		xs := append(xs[:1:1], 9)
		_ = xs
	}
	{
		xs := append(xs, 9)
		xs[0] = 7
	}
	{
		xs := xs[:1]
		xs = append(xs, 9)
	}
	{
		var xs = xs[:1]
		xs[0] = 7
	}
	if xs := xs[:1]; len(xs) == 1 {
		xs[0] = 7
	}
	m := map[int][]int{1: {1}, 2: {3, 4}}
	m[key{1}.n] = append(m[key{2}.n], 9)
	m[[1]int{1}[0]] = m[[1]int{2}[0]][:1]
}

// Two elements that differ only in the index.
//
//lean:system
func OtherElement() {
	s := [][]int{{1}, {2}, {3}}
	i := 1
	s[i+1] = append(s[i-1], 5)
	s[0] = append(s[1], 5)
	s[i+1] = append(s[i+1], 5) // accepted
	s[0] = append(s[0], 5)     // accepted
}
