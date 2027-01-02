// Package longarray has array and slice literals with many elements that have no value (issue
// #338). The contract of each function Bad… is false.
package longarray

var big = [2 * 1024 * 1024]byte{42}

var zero [2 * 1024 * 1024]byte

var mid = [9000]int{0: 1, 5000: 7, 8, 8999: 9}

var list = []int{3, 4000: 5}

var rows = [2000][3]int{1: {4, 5}}

// short has each element in the model.
var short = [5]int{1: 2}

type point struct {
	a int
	b string
}

// line has a point in it.
type line struct {
	p point
	q [2]point
}

var points = [1100]point{3: {1, "q"}}

var some = []point{{1, "q"}, 1100: {2, "r"}}

var pairs = [1100][2]point{3: {{1, "a"}}}

var lines = [2000]line{{p: point{a: 4}}, 1999: {q: [2]point{{2, "x"}, {3, "y"}}}}

// Point reads each of the variables with structs.
//
//lean:requires 0 <= i && i < 1100
//lean:ensures true
func Point(i int) (int, string, string) {
	if len(some) < 1101 {
		return 0, "", ""
	}
	n := len(points) + points[3].a + some[i].a + lines[0].p.a + lines[1999].p.a
	for _, x := range pairs[3] {
		n += x.a
	}
	for _, x := range lines[1999].q {
		n += x.a
	}
	return n, points[i].b, some[1100].b
}

//lean:ensures result == 1100
func Points() int { return len(points) }

//lean:ensures result == 2097152
func Len() int { return len(big) }

// Ends has no index out of range.
//
//lean:ensures true
func Ends() int {
	return int(big[0]) + int(big[len(big)-1]) + int(zero[len(zero)-1]) + short[4]
}

// List reads a slice: a proof does not know the length of a variable.
//
//lean:ensures true
func List() int {
	if len(list) < 4001 {
		return 0
	}
	return list[4000] + list[1] + len(list)
}

// Rows adds two of the arrays in an array.
//
//lean:ensures true
func Rows() int {
	n := 0
	for _, x := range rows[1] {
		n += x
	}
	for _, x := range rows[1999] {
		n += x
	}
	return n
}

//lean:requires 0 <= i && i < 9000
//lean:ensures true
func Mid(i int) int { return mid[i] }

//lean:ensures result == 6
func Local() int {
	a := [5000]int{2: 6}
	return a[2] + a[4999]
}

//lean:ensures result == 2097151
func BadLen() int { return len(big) }

//lean:requires 0 <= i && i <= 9000
//lean:ensures true
func BadMid(i int) int { return mid[i] }

//lean:ensures result == 6
func BadLocal() int {
	a := [5000]int{2: 6}
	return a[1] + a[4999]
}
