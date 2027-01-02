// Package reject calls methods that the model of lib does not have (issue #1856).
package reject

import "example.com/ifacepkg/lib"

//lean:ensures true
func Call() int { return lib.OneV().M() }

//lean:ensures true
func Deferred() {
	defer lib.OneV().M()
}
