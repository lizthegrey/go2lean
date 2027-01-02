// Package parampart has functions that return a part of a slice parameter
// through a variable, and callers that only read it.
package parampart

import "bytes"

//lean:requires len(a) > 0
//lean:ensures len(result) == len(a)-1
func tail(a []int) []int {
	a = a[1:]
	return a
}

func same(a []int) []int {
	b := a
	return b
}

func longer(a, b []int) []int {
	r := a
	if len(b) > len(a) {
		r = b
	}
	return r
}

func trimmed(b []byte) (rest []byte) {
	rest = bytes.TrimSpace(b)
	return rest
}

// Rest has two results, one of them a part of the parameter.
func Rest(b []byte) (int, []byte) {
	b = bytes.TrimLeft(b, " ")
	n := len(b)
	b = bytes.TrimRight(b, " ")
	return n, b
}

// Skip calls itself with a part of its parameter.
//
//lean:decreases len(b)
func Skip(b []byte) []byte {
	b = bytes.TrimSpace(b)
	if len(b) == 0 || b[0] != '#' {
		return b
	}
	return Skip(b[1:])
}

func Count(a []int) int {
	rest := a
	n := 0
	//lean:decreases len(rest)
	for len(rest) > 1 {
		rest = tail(rest)
		n++
	}
	return n
}

func Read(a, b []int) int {
	r := longer(same(a), b)
	return len(r) + len(a)
}

// After writes the slice when the part is not used any more.
func After(n int) int {
	a := []int{1, 2, n}
	r := tail(a)
	x := r[0]
	a[1] = 7
	return x + a[1]
}

func Trim(b []byte) int { return len(trimmed(b)) }

func Append(n int) int {
	a := []int{1, n}
	b := append([]int(nil), a...)
	a[1] = 5
	return b[1]
}
