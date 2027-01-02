// Package sysswitch has a switch in a concurrent program: internal/explore runs
// more of them.
package sysswitch

// Values has a value, a default that is not the last clause, and fallthrough.
//
//lean:system
func Values() {
	ch := make(chan int, 1)
	ch <- 3
	n := 0
	switch v := <-ch; v {
	default:
		n = 1
	case 1, 2:
		n = 2
		fallthrough
	case 3:
		if n == 0 {
			break
		}
		n = 3
	}
}

// Conditions has no value.
//
//lean:system
func Conditions() {
	x := 5
	switch {
	case x < 3:
		x = 1
	case x < 10:
		x = 2
	}
}

// Loop has a continue that is for the loop, and a break that is not.
//
//lean:system
func Loop() {
	n := 0
	for i := 0; i < 3; i++ {
		switch i {
		case 1:
			continue
		case 2:
			break
		}
		n++
	}
}
