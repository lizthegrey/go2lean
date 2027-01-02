package varfunc

// Function literals that a package-level variable can hold.

var double = func(x int) int { return 2 * x }

//lean:ensures true
func Double() int { return double(1) }

//lean:heap
type P struct{ n int }

var isNil = func(p *P) bool { return p == nil }

//lean:ensures true
func IsNil(p *P) bool { return isNil(p) }
