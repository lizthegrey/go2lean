package liberrsreject

import (
	"context"
	"errors"
	"net/http"
	"os"
	"os/exec"
)

// A case with two expressions, and a switch with a tag.
func Two(err error, b bool) bool {
	var e *exec.ExitError
	switch {
	case b, errors.As(err, &e):
		return true
	}
	return false
}

func TwoFirst(err error, b bool) bool {
	var e *exec.ExitError
	switch {
	case errors.As(err, &e), b:
		return true
	}
	return false
}

func Tag(err error) bool {
	var e *exec.ExitError
	switch true {
	case errors.As(err, &e):
		return true
	}
	return false
}

// The model has the exit code and the text only.
func Stderr(err error) int {
	var e *exec.ExitError
	if errors.As(err, &e) {
		return len(e.Stderr)
	}
	return 0
}

func State(err error) bool {
	var e *exec.ExitError
	if errors.As(err, &e) {
		return e.ProcessState != nil
	}
	return false
}

func Pid(err error) int {
	var e *exec.ExitError
	if errors.As(err, &e) {
		return e.Pid()
	}
	return 0
}

func Literal() exec.ExitError {
	return exec.ExitError{Stderr: []byte("x")}
}

func Value(s *os.ProcessState) exec.ExitError {
	return exec.ExitError{s, nil}
}

func Code(s *os.ProcessState) int { return s.ExitCode() }

// A value of the type, not a pointer.
func Copy(e exec.ExitError) int { return e.ExitCode() }

func AsError() error { return &exec.ExitError{} }

// *exec.ExitError implements the interface, which has no case for it.
type Coder interface{ ExitCode() int }

func Exited(x any) bool {
	_, ok := x.(Coder)
	return ok
}

// Not sentinels of the model.
func Hijacked(err error) bool { return errors.Is(err, http.ErrHijacked) }

func Set() { context.Canceled = errors.New("x") }

// Writes to a field that the model does not have.
func SetNil(e exec.ExitError) int {
	e.Stderr = nil
	return e.ExitCode()
}

func SetBytes(e exec.ExitError) int {
	e.Stderr = []byte("abc")
	return e.ExitCode()
}

func SetByte(e exec.ExitError) int {
	e.Stderr[0] = 1
	return e.ExitCode()
}
