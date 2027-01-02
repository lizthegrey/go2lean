// Package r has calls in an init function and in a first value that break the requires
// lines of package q.
package r

import "example.com/depreads/q"

var made int

func setMade(n int) { made = n }

func init() {
	b := []byte{0}
	q.Helper(b, -1)
	setMade(int(b[0]))
}

var _ = q.Helper([]byte{0}, -1)

//lean:ensures true
func Made() int { return made }
