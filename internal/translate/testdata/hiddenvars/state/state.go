// Package state has trusted functions that read a variable in the state of another package. The
// contract does not say that this variable is the same after the call. Both also reads one that
// is in no state, so it is an input.
package state

import "example.com/hidden/store"

//lean:trusted
//lean:ensures true
func Get() int { return store.Get() }

//lean:trusted
//lean:ensures true
func Both() bool { return store.Get() > 0 && store.Len() > 0 }
