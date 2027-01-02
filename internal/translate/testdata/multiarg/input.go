// Package multiarg gives all results of a call to another call, f(g()): the
// model would give f one tuple, so each is rejected with one reason, and none
// with an internal error (issues #815 and #817). fmttuple has the print calls
// that take the results as one opaque argument.
package multiarg

import (
	"bytes"
	"errors"
	"fmt"
	"log"
	"os"
	"strings"
)

func format() (string, int) { return "%d", 1 }

func two() (int, int) { return 1, 2 }

func add(a, b int) int { return a + b }

func texts() (string, string) { return "a", "b" }

func errs() (error, error) { return nil, nil }

func slice() ([]int, int) { return nil, 1 }

func entry() (map[string]int, string) { return nil, "a" }

func buffer() (*bytes.Buffer, string, int) { return nil, "%d", 1 }

// Sprintf, Errorf and the format functions of log: the format is a part of the
// tuple.
func Sprintf() string { return fmt.Sprintf(format()) }

func Errorf() error { return fmt.Errorf(format()) }

func Printf() { fmt.Printf(format()) }

func LogPrintf() { log.Printf(format()) }

func Logger() { log.New(os.Stderr, "", 0).Printf(format()) }

func Fprintf() { fmt.Fprintf(buffer()) }

// Deferred calls of a function of the package and of the library.
func Defer() { defer add(two()) }

func DeferPrintf() { defer fmt.Printf(format()) }

// Calls of the package, of the library and of the builtin functions.
func Call() int { return add(two()) }

func Rename() error { return os.Rename(texts()) }

func Is() bool { return errors.Is(errs()) }

func Contains() bool { return strings.Contains(texts()) }

func Append() []int { return append(slice()) }

func Delete() { delete(entry()) }

// A call that has several results itself, in a return and in an assignment.
func Return() (int, int) { return swap(two()) }

func Define() int {
	x, y := swap(two())
	return x + y
}

func Assign() (x, y int) {
	x, y = swap(two())
	return x, y
}

func Variadic() (int, bool) { return more(two()) }

func Value(f func(a, b int) (int, int)) (int, int) { return f(two()) }

func Cut() (string, string, bool) { return strings.Cut(texts()) }

func swap(a, b int) (int, int) { return b, a }

func more(a, b int, xs ...int) (int, bool) { return a, len(xs) > b }

// One result is an argument as usual.
func Good() string { return fmt.Sprintf("%d", add(1, 2)) }
