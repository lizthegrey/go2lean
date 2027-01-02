// Package truststateful gives the functions of depstateful to the translated code (issue #1077).
package truststateful

import "example.com/fmtcross/depstateful"

//lean:trusted
func Call() func() int { return depstateful.Counter() }

//lean:trusted
func Via() func() int { return depstateful.Via() }

//lean:trusted
func Method() func() int { return (&depstateful.C{}).Inc }

//lean:trusted
func Var() func() int { return depstateful.Hook }

//lean:trusted
func Field() func() int { h := &depstateful.H{}; h.Set(); return h.F }

// One is no error.
//
//lean:trusted
func One() func() int { return depstateful.One() }

// Inside calls the function in a variable of depstateful later.
//
//lean:trusted
func Inside() func() int { return func() int { return depstateful.Hook() } }

// Now calls it before it returns, which is no error.
//
//lean:trusted
func Now() func() int { n := depstateful.Hook(); return func() int { return n } }

//lean:trusted
func Bound() func() int { return depstateful.Held.Call }

// Number calls the method only.
//
//lean:trusted
func Number() func() int { n := depstateful.Held.Call(); return func() int { return n } }
