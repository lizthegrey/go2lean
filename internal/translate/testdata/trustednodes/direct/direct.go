// Package direct has trusted functions that read and write a node of the package dep in their own
// body: the state of dep is unknown after each one (issue #1876).
package direct

import "example.com/trustednodes/dep"

//lean:trusted
//lean:ensures true
func Field(c *dep.Cache) { c.Node().V++ }

//lean:trusted
//lean:ensures true
func Local(c *dep.Cache) {
	n := c.Node()
	n.Next = n
}

//lean:trusted
//lean:ensures true
func Read(c *dep.Cache) int { return c.Node().V }

//lean:may_panic
//lean:ensures true
func F(c *dep.Cache) int {
	x := c.Get()
	Field(c)
	Local(c)
	return c.Get() - x + Read(c)
}
