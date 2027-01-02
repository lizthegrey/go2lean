// Package other runs the method of an error of a caller that it has in a variable.
package other

var err error

func Keep(e error) { err = e }

func Touch() {
	if err != nil {
		_ = err.Error()
	}
}

// Quiet runs no method.
func Quiet() {}
