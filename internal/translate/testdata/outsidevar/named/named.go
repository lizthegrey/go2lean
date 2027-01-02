// Package named has a type of its own with the method that it calls on the error of a caller.
package named

var err error

func Keep(e error) { err = e }

type quiet struct{}

func (quiet) Poke() {}

func Touch() {
	if p, ok := err.(interface{ Poke() }); ok {
		p.Poke()
	}
}
