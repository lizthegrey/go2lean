// Package bad has callers with no directive.
package bad

import "mayblockpkg/lib"

//lean:ensures true
func NoDirective(n int) int { return lib.Wait(n) }

//lean:may_panic
func PanicCaller(l lib.Loop) int { return l.Run() }

type runner interface{ Run() int }

type own struct{ lib.Loop }

//lean:may_block
func Promoted(o own) int { return o.Run() }

//lean:ensures true
func ByInterface(r runner) int { return r.Run() }

//lean:ensures true
func Use(o own) int { return ByInterface(o) }
