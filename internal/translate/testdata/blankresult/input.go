// Package blankresult has contracts on results with the name _.
package blankresult

import "errors"

var ErrZero = errors.New("zero")

// One has one result: its name is result.
//
//lean:requires 0 <= x && x < 100
//lean:ensures result == x+1
func One(x int) (_ int) { return x + 1 }

// Two names the first result by its place, and the second one by its name.
//
//lean:requires b != -1
//lean:ensures (err != nil) == (b == 0)
//lean:ensures err != nil ==> result0 == 0
//lean:ensures err == nil && a >= 0 && b > 0 ==> result0 == a/b
func Two(a, b int) (_ int, err error) {
	if b == 0 {
		err = ErrZero
		return
	}
	return a / b, nil
}

// Three has two of them.
//
//lean:ensures result0 == x && n == 7 && result2 == (x == 7)
func Three(x int) (_ int, n int, _ bool) {
	n = 7
	return x, n, x == n
}

// Taken has a parameter with the name: a contract cannot name the first result.
//
//lean:ensures result0 == 3 ==> err == nil
func Taken(result0 int) (_ int, err error) {
	if result0 == 3 {
		return 4, nil
	}
	return result0, ErrZero
}

// Other has a result with the name.
//
//lean:ensures result0 == 2
func Other() (_ int, result0 int) { return 1, 2 }

type base struct{ n int }

type outer struct {
	base
	k int
}

// Promoted reads a promoted field in its contract.
//
//lean:requires o != nil
//lean:ensures result0 == o.n && ok
func Promoted(o *outer) (_ int, ok bool) { return o.n, true }

// Use calls them.
//
//lean:ensures result == 5
func Use() int {
	q, err := Two(8, 2)
	if err != nil {
		return 5
	}
	return One(q)
}
