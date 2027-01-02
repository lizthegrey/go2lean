// Package harnessappend declares append, which the Go test needs from Go (issue #868).
package harnessappend

func append(n int) int { return n + 1 }

func F(n int) int { return append(n) }
