// Package switches calls a method that it finds in the error of a caller with a type switch.
package switches

type Poker interface{ Poke() }

var err error

func Keep(e error) { err = e }

func Touch() {
	switch p := err.(type) {
	case Poker:
		p.Poke()
	}
}

// Get gives the value of the caller.
func Get() Poker {
	switch p := err.(type) {
	case Poker:
		return p
	}
	return nil
}
