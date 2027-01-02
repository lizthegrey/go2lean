// Package tool imports packages that no module of the build has: go build
// fails, so it is in no program.
package tool

import (
	_ "./local"
	_ "example.com/missing"
	_ "example.com/missing@v1.0.0"
	_ "nodomain/missing"
)
