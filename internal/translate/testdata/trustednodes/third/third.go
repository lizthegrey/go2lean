// Package third has trusted functions that write a node of the package dep through a function of a
// third package (issue #1876).
package third

import (
	"example.com/trustednodes/bumps"
	"example.com/trustednodes/dep"
)

//lean:trusted
//lean:ensures true
func Call(c *dep.Cache) { bumps.Bump(c) }

//lean:trusted
//lean:ensures true
func Write(c *dep.Cache) { *bumps.Find(c) = 2 }

//lean:trusted
//lean:ensures true
func Skip(c *dep.Cache) int { return bumps.Skip(c) }
