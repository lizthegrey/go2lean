// Package trustedasmothers has assembly that a trusted function calls, and that
// code with no contract calls too. That code is left out.
package trustedasmothers

//go:noescape
func fill(dst []byte, v byte)

// Fill calls the assembly.
//
//lean:trusted
//lean:ensures len(dst) == len(old(dst))
func Fill(dst []byte, v byte) { fill(dst, v) }

//lean:ensures len(b) == len(old(b))
func Twice(b []byte) {
	Fill(b, 1)
	Fill(b, 2)
}

// Raw has no contract, and nothing with one uses it.
func Raw(b []byte) { fill(b, 3) }

// Both uses Raw.
func Both(b []byte) {
	Raw(b)
	Fill(b, 4)
}

func cpu() int

//lean:trusted
//lean:ensures 0 <= result
func CPU() int { return cpu() }

// rawCPU returns only a number.
func rawCPU() int { return cpu() }
