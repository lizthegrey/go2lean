// Package asserts calls a method that it finds in the error of a caller.
package asserts

var err error

func Keep(e error) { err = e }

func Touch() {
	if p, ok := err.(interface{ Poke() }); ok {
		p.Poke()
	}
}
