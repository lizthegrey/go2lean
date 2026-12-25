package errs

import (
	"context"
	"errors"
	"fmt"
	"net/http"
	"os/exec"
	"strconv"
)

// ExitCode gives the exit code of a command for its environment: "0" if it
// succeeded, the code of an *exec.ExitError, and else "" (hookEnv of Kit).
//
//lean:ensures succeeded ==> result == "0"
//lean:ensures !succeeded && err == nil ==> result == ""
func ExitCode(succeeded bool, err error) string {
	exitCode := ""
	var exitErr *exec.ExitError
	switch {
	case succeeded:
		exitCode = "0"
	case errors.As(err, &exitErr):
		exitCode = strconv.Itoa(exitErr.ExitCode())
	}
	return exitCode
}

// Stop gives the error of a run that stops: a sentinel of the standard
// library, in a wrapper if wrap is true.
//
//lean:ensures kind < 0 || kind > 2 ==> result == nil
//lean:weak the contract of StopKind says which error it is
func Stop(kind int, wrap bool) error {
	var err error
	switch kind {
	case 0:
		err = context.Canceled
	case 1:
		err = context.DeadlineExceeded
	case 2:
		err = http.ErrServerClosed
	}
	if err != nil && wrap {
		return fmt.Errorf("stop: %w", err)
	}
	return err
}

// StopKind gives the number of the first sentinel that errors.Is finds.
//
//lean:ensures err == nil ==> result == -1
//lean:ensures err == context.Canceled ==> result == 0
//lean:ensures err == context.DeadlineExceeded ==> result == 1
//lean:ensures err == http.ErrServerClosed ==> result == 2
func StopKind(err error) int {
	switch {
	case errors.Is(err, context.Canceled):
		return 0
	case errors.Is(err, context.DeadlineExceeded):
		return 1
	case errors.Is(err, http.ErrServerClosed):
		return 2
	}
	return -1
}

// StopTwice is StopKind of Stop, and the text of the error.
//
//lean:weak the example is a test of the models of the sentinels with run-diff
func StopTwice(kind int, wrap bool) (int, string) {
	err := Stop(kind, wrap)
	if err == nil {
		return StopKind(err), ""
	}
	return StopKind(err), err.Error()
}
