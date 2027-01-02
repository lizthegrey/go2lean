// Package both asserts to an interface that an error type of package app
// implements: the model of an error does not tell which it is.
package both

import "example.com/ifacedep/app"

func Is(err error) bool {
	var x any = err
	_, ok := x.(interface{ Code() int })
	return ok
}

func Run() bool { return Is(nil) && app.Run() }
