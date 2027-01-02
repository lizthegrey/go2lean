// Package user calls a package whose Mem has the world only.
package user

import "example.com/hidden/world"

//lean:ensures result == 3
func Three() int {
	world.Touch()
	return world.Use(3)
}
