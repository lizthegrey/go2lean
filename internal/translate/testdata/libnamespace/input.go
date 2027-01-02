package Exec

import (
	"errors"
	"os/exec"
)

// The namespace of the package is Exec_, so that it does not hide the type
// Exec.ExitError of the library. In Go the result is false.
type ExitError struct{ N int }

func (e *ExitError) Error() string { return "mine" }

//lean:ensures !result
func Mine() bool {
	var err error = &ExitError{N: 1}
	var a *exec.ExitError
	return errors.As(err, &a)
}
