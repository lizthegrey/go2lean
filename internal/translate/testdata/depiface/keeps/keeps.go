// Package keeps runs a value that it got in an earlier call.
package keeps

type Runner interface{ Run() error }

var last Runner

//lean:trusted
func Set(x Runner) { last = x }

//lean:trusted
func Go() { _ = last.Run() }

// Hook can be Go.
var Hook = Go

type e struct{}

// Error runs the value too.
//
//lean:trusted
func (e) Error() string { _ = last.Run(); return "e" }

//lean:trusted
func Err() error { return e{} }
