// Package app calls the functions of lib.
package app

import "mayblockpkg/lib"

//lean:may_block
//lean:ensures result == 0
func Good(n int) int { return lib.Wait(n) }

//lean:may_block
func GoodMethod(l lib.Loop) int { return l.Run() }
