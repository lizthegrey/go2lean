package leandef

import "example.com/fmtcross/depleandef"

// The code cannot use a //lean:def function of another package (issue #1435).
//
//lean:ensures true
func F(n int) bool { return depleandef.Pos(n) }

//lean:ensures true
func G(n int) int { return depleandef.Abs(n) }
