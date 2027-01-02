// Package recoverlit defers a function literal that recovers, and has returns before the
// defer (issue #1453).
package recoverlit

import "errors"

var ErrShort = errors.New("short")

// At has a contract for the literal. The return before the defer does not run it.
//
//lean:ensures len(s) == 0 ==> ret == -7
//lean:ensures len(s) > 0 && 0 <= i && i < len(s) ==> ret == int(s[i])
//lean:ensures len(s) > 0 && !(0 <= i && i < len(s)) ==> ret == -1
func At(s []uint8, i int) (ret int) {
	const bad = -1
	if len(s) == 0 {
		return -7
	}
	//lean:ensures panicking() ==> ret == -1
	//lean:ensures !panicking() ==> ret == old(ret)
	defer func() {
		if recover() != nil {
			ret = bad
		}
	}()
	return int(s[i])
}

//lean:ensures result == (len(s) == 0)
func empty(s []uint8) bool { return len(s) == 0 }

// Zero has two returns before the defer, and the second one reads the parameter that the
// rest writes.
//
//lean:ensures len(s) == len(old(s))
func Zero(s []uint8, i int) (n int, err error) {
	if empty(s) {
		return 0, ErrShort
	}
	if s[0] == 0 {
		return 1, nil
	}
	//lean:ensures (err == nil) == (old(err) == nil && !panicking())
	defer func() {
		if r := recover(); r != nil {
			err = ErrShort
		}
	}()
	s[0] = 0
	s[i] = 0
	return 2, nil
}

// Value reads a parameter that does not change, and gets another one at the defer.
//
//lean:requires 0 <= j && j < 100 && 0 <= k && k < 100
//lean:ensures len(s) < 2 ==> ret == k + old(j)
func Value(s []uint8, j, k int) (ret int) {
	//lean:requires 0 <= at && at < 100 && 0 <= k && k < 100
	//lean:ensures panicking() ==> ret == at + k
	defer func(at int) {
		if recover() != nil {
			ret = at + k
		}
	}(j)
	j = 9
	return int(s[1]) + j
}

type T struct{ n int }

// Method has no contract for the literal.
//
//lean:ensures true
func (t T) Method(s []uint8) (ret int) {
	defer func() { recover() }()
	return int(s[t.n])
}
