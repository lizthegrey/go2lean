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
