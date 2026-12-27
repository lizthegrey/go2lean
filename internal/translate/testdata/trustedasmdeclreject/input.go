// Package trustedasmdeclreject has functions with no body and a contract that
// go2lean does not take.
package trustedasmdeclreject

var last []byte

// keep has no //go:noescape line, so it can put dst in last.
//
//lean:trusted
func keep(dst []byte)

// blank has a parameter with no name.
//
//lean:trusted
//go:noescape
func blank(_ []byte)

type T struct{ n int }

// method is a method.
//
//lean:trusted
//go:noescape
func (t *T) method()

// contract is not trusted.
//
//lean:ensures len(dst) == 0
//go:noescape
func contract(dst []byte)

//lean:ensures true
func Use(dst []byte, t *T) {
	keep(dst)
	blank(dst)
	t.method()
	contract(dst)
}

var lastNames []string

// names can put a in lastNames: a string holds a pointer.
//
//lean:trusted
//go:noescape
func names(a []string)

// buf can return the same memory twice.
//
//lean:trusted
//lean:ensures len(result) == 4
func buf() []byte

//lean:ensures result == 1
func Twice() int {
	a, b := buf(), buf()
	a[0] = 1
	b[0] = 2
	return int(a[0])
}

var counter int

// size gets only a number.
//
//lean:trusted
func size(n int) int

// Counts uses a variable that changes.
//
//lean:ensures true
func Counts() int {
	counter++
	return size(3) + counter
}
