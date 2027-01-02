// Package outside counts what it reads from a reader of the caller (go2lean issue #1161). The Read
// of such a reader can call Reset or Count, so after a call of it the count is an unknown one: a
// contract can say what a function writes after the call, and not that the count is the same.
package outside

import "io"

var count int

// Reset sets the count to zero.
//
//lean:ensures count == 0
func Reset() { count = 0 }

// Count gives the count. It runs no code of the caller, so its default frame says that nothing
// changes.
//
//lean:ensures result == count
func Count() int { return count }

// Fill reads all of b from r. Its contract says nothing about the count.
//
//lean:may_panic
//lean:ensures len(b) == len(old(b))
func Fill(r io.Reader, b []byte) error {
	_, err := io.ReadFull(r, b)
	return err
}

// Set reads b from r and then sets the count, so the count is known at the end.
//
//lean:may_panic
//lean:ensures count == n && len(b) == len(old(b))
func Set(r io.Reader, b []byte, n int) error {
	err := Fill(r, b)
	count = n
	return err
}

// Rounds reads n bytes, one at a time. The invariant says nothing about the count.
//
//lean:may_panic
//lean:requires n >= 0
//lean:ensures done == n && count == n
func Rounds(r io.Reader, n int) (done int) {
	count = 0
	b := make([]byte, 1)
	//lean:invariant 0 <= done && done <= n && len(b) == 1
	//lean:decreases n - done
	for done < n {
		io.ReadFull(r, b)
		done++
	}
	count = done
	return done
}
