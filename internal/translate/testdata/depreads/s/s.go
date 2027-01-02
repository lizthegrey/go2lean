// Package s gives a package-level variable to assembly that only reads it. A package that
// imports s can call Mark with a negative i, and then Next can write marks.
package s

import "example.com/depreads/q"

var marks [1]byte

//lean:requires 0 <= i && i <= 1
func Mark(i int) { q.Next(marks[:], i) }

//lean:ensures result == 0
func Marks() byte { return marks[0] }

var held [1]byte

func tab() []byte { return held[:] }

// MarkTab gets the memory of held from tab.
//
//lean:requires 0 <= i && i <= 1
func MarkTab(i int) { q.Next(tab(), i) }
