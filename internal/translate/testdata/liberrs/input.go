package liberrs

import (
	"context"
	"errors"
	"fmt"
	"net/http"
	"os/exec"
	"strconv"
)

// errors.Is and == with the sentinels of context and net/http, as Kit uses
// them (issue #928).
//
//lean:ensures err == nil ==> !result
func Cancelled(err error) bool {
	return errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded)
}

//lean:ensures !result
func Different() bool {
	err := fmt.Errorf("stopped: %w", context.Canceled)
	return errors.Is(err, context.DeadlineExceeded) || errors.Is(err, http.ErrServerClosed) || !errors.Is(err, context.Canceled)
}

func Serve(err error) string {
	if err != nil && err != http.ErrServerClosed {
		return "failed"
	}
	return "closed"
}

func Text(deadline bool) string {
	if deadline {
		return context.DeadlineExceeded.Error()
	}
	return http.ErrServerClosed.Error()
}

// The exit code of a command, with errors.As in a case of a switch: Go makes
// the call only if the case before it does not match.
//
//lean:ensures phase == "succeeded" ==> result == "0"
//lean:ensures phase != "succeeded" && err == nil ==> result == ""
func ExitCode(phase string, err error) string {
	exitCode := ""
	var exitErr *exec.ExitError
	switch {
	case phase == "succeeded":
		exitCode = "0"
	case errors.As(err, &exitErr):
		exitCode = strconv.Itoa(exitErr.ExitCode())
	}
	return exitCode
}

// Not an *exec.ExitError.
//
//lean:ensures !result
func NoExit(s string) bool {
	err := fmt.Errorf("run: %w", errors.New(s))
	var exitErr *exec.ExitError
	return errors.As(err, &exitErr)
}

type CodeErr struct{ Code int }

func (e CodeErr) Error() string { return "code" }

// errors.As in the first case, in two cases, and a case after them.
//
//lean:ensures err == nil && n > 3 ==> result == 1
//lean:ensures err == nil && n <= 3 ==> result == 2
func Cases(err error, n int) int {
	var ce CodeErr
	var ne *strconv.NumError
	switch {
	case errors.As(err, &ce):
		return ce.Code
	case !errors.As(err, &ne):
		if n > 3 {
			return 1
		}
	case n > 5:
		return 3
	default:
		n = len(ne.Num)
		return n
	}
	return 2
}

// The case that matches first writes nothing: the target of the errors.As in
// the later case keeps its value.
//
//lean:ensures result == 7
func First() int {
	ce := CodeErr{Code: 7}
	var err error = CodeErr{Code: 9}
	switch {
	case true:
	case errors.As(err, &ce):
		return 0
	}
	return ce.Code
}

//lean:ensures result == 9
func Second() int {
	ce := CodeErr{Code: 7}
	var err error = CodeErr{Code: 9}
	switch {
	case errors.Is(err, context.Canceled):
	case errors.As(err, &ce):
	}
	return ce.Code
}

// Each case returns.
//
//lean:ensures err == nil ==> result == 1
func Last(err error) int {
	var e *exec.ExitError
	switch {
	case err == nil:
		return 1
	case errors.As(err, &e):
		return e.ExitCode()
	default:
		return 3
	}
}

// An *exec.ExitError in an any implements these interfaces, and no other
// error of the model does.
func Exited(x any) bool {
	_, ok := x.(interface{ ExitCode() int })
	return ok
}

func Method(x any) int {
	switch x.(type) {
	case interface{ String() int }:
		return 1
	case interface {
		Error() string
		Unwrap() error
		String() string
	}:
		return 2
	case interface{ Sys() interface{} }:
		return 3
	case interface{ Success() (ok bool) }:
		return 5
	case error:
		return 4
	}
	return 0
}

func Dyn(kind int) (bool, int) {
	var err error = errors.New("e")
	if kind == 1 {
		err = context.Canceled
	}
	return Exited(err), Method(err)
}

// An interface of the package that nothing implements.
type Lone interface{ Lonely() int }

func Alone(x any) int {
	if _, ok := x.(Lone); ok {
		return 1
	}
	return 7
}

// *exec.ExitError implements the interface.
type Coder interface{ ExitCode() int }

func CodeOf(x any) int {
	if _, ok := x.(Coder); ok {
		return 1
	}
	return -2
}

// Exec has the name of the namespace of the model of *exec.ExitError, and
// its method the name of the type.
type Exec struct{ N int }

func (e Exec) ExitError() int { return e.N }

func Named(err error) int {
	var e *exec.ExitError
	if errors.As(err, &e) {
		return e.ExitCode()
	}
	return Exec{N: 4}.ExitError()
}
