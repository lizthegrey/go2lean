package p

import bits "unicode/utf8"

// bits is another package in others.go.
func thirdRune(f func(x int)) { f(bits.RuneLen('é')) }
