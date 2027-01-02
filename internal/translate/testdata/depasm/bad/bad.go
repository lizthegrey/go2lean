// Package bad runs the assembly of package q before its functions, through a
// function of q that go2lean leaves out. Early returns 2 if the assembly writes 1.
package bad

import "example.com/depasm/q"

var n, twice int

func init() { early() }

func early() {
	b := []byte{0}
	q.Raw(b)
	n = int(b[0])
}

func init() { twice = n * 2 }

//lean:ensures result == 0
func Early() int { return twice }

//lean:ensures len(b) == len(old(b))
func G(b []byte) { q.Fill(b) }
