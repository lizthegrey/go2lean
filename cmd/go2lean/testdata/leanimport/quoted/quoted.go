// Package quoted names a module that go2lean seems to make.
//
//lean:import «Evil_gen»
package quoted

// F gives 1.
//
//lean:ensures result == 2
func F() int { return 1 }
