// Package contract has contracts that read a node of another package (issue #1785).
package contract

import "example.com/depnode/lib"

//lean:requires l.Head != nil && l.Head.V == 5
//lean:ensures result == 1
func Requires(l lib.List) int { lib.Bump(); return 1 }

//lean:ensures e.V == old(e.V)
func Ensures(e lib.Embeds) int { lib.Bump(); return 1 }

//lean:ensures result == 3
func Invariant(e lib.Embeds) int {
	i := 0
	//lean:invariant e.V == e.V && i <= 3
	//lean:decreases 3 - i
	for i < 3 {
		i++
	}
	return i
}
