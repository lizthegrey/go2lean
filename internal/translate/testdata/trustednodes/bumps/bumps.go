// Package bumps writes a node of the package dep.
package bumps

import "example.com/trustednodes/dep"

func Bump(c *dep.Cache) { c.Node().V++ }

func Find(c *dep.Cache) *int { return &c.Node().V }

// Skip does nothing with c.
func Skip(c *dep.Cache) int { return 1 }
