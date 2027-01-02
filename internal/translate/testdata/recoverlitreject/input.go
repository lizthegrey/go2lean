// Package recoverlitreject has deferred function literals that recover, and code before
// the defer, that go2lean rejects (issue #1453).
package recoverlitreject

// Writes changes a parameter after the panic.
//
//lean:ensures true
func Writes(s []uint8, i int) (ret int) {
	defer func() {
		if recover() != nil {
			s[0] = 9
		}
	}()
	return int(s[i])
}

// Changes reads a variable that changes after the defer.
//
//lean:ensures ret != 9
func Changes(s []uint8, k int) (ret int) {
	defer func() {
		if recover() != nil {
			ret = k
		}
	}()
	k = 9
	return int(s[1])
}

// Inner does not recover: another literal calls recover.
//
//lean:ensures true
func Inner(s []uint8) (ret int) {
	defer func() {
		func() { recover() }()
	}()
	return int(s[1])
}

// Plain has no recover.
//
//lean:ensures true
func Plain() (ret int) {
	defer func() { ret++ }()
	return 1
}

// Variable defers a variable that holds the literal.
//
//lean:ensures true
func Variable(s []uint8) (ret int) {
	f := func() { recover() }
	defer f()
	return int(s[1])
}

// Set, Local, Init, Panics, Naked, Reads and Put have other code before the defer.
//
//lean:ensures true
func Set(s []uint8) (ret int) {
	ret = 5
	defer func() { recover() }()
	return int(s[1])
}

//lean:ensures true
func Local(s []uint8) (ret int) {
	n := len(s)
	defer func() { recover() }()
	n++
	return int(s[n])
}

//lean:ensures true
func Init(s []uint8) (ret int) {
	if n := len(s); n == 0 {
		return 0
	}
	defer func() { recover() }()
	return int(s[1])
}

//lean:ensures true
func Panics(s []uint8) (ret int) {
	if len(s) == 0 {
		panic("empty")
	}
	defer func() { recover() }()
	return int(s[1])
}

//lean:ensures true
func Naked(s []uint8) (ret int) {
	if len(s) == 0 {
		return
	}
	defer func() { recover() }()
	return int(s[1])
}

//lean:ensures true
func Reads(s []uint8) (ret int) {
	if len(s) == 0 {
		return ret + 1
	}
	defer func() { recover() }()
	return int(s[1])
}

func put(s []uint8) bool {
	s[0] = 1
	return true
}

//lean:ensures true
func Put(s []uint8) (ret int) {
	if put(s) {
		return 0
	}
	defer func() { recover() }()
	return int(s[1])
}
