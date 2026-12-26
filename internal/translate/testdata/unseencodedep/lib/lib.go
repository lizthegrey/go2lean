// Package lib runs function values for package use.
package lib

type S struct{ F func() int }

func Run(f func() int) int { return f() }

func (s S) Do() int { return s.F() }

func Same(f func() int) func() int { return f }

func Add(k int) func() int { return func() int { return k } }
