// Package path has trusted functions that write a node of the package dep through a field, and
// through an embedded pointer, where no expression has the type of the node (issue #1876).
package path

import "example.com/trustednodes/dep"

//lean:trusted
//lean:ensures true
func Field(c *dep.Open) { c.L.V++ }

//lean:trusted
//lean:ensures true
func Embedded(c *dep.Emb) { c.V++ }
