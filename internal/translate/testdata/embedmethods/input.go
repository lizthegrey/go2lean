// Package embedmethods has structs that embed an error or a pointer: they have its
// methods too.
package embedmethods

import (
	"fmt"
	"io"
)

type stack []uintptr

func (s *stack) Format(st fmt.State, verb rune) { io.WriteString(st, "stack") }

//lean:requires s != nil
func (s *stack) Len() int { return len(*s) }

func (s stack) at(i, j int, more ...int) int { return i + j + len(more) }

// withError has the shape of withStack of pkg/errors, without the stack.
type withError struct {
	error
	n int
}

func (w *withError) Cause() error { return w.error }

//lean:requires w != nil
func (w *withError) Unwrap() error { return w.error }

func (w *withError) Format(s fmt.State, verb rune) { io.WriteString(s, w.Error()) }

//lean:requires err != nil
func Wrap(err error) error { return &withError{err, 1} }

// trace has its own Format, and Len and at of the embedded pointer.
type trace struct {
	*stack
	msg string
}

func (t *trace) Format(s fmt.State, verb rune) { io.WriteString(s, t.msg); t.stack.Format(s, verb) }

//lean:requires t.stack != nil
func Depth(t trace) int { return t.Len() + t.at(1, 2, 3, 4) }

// outer gets the methods of trace, also those of its embedded pointer.
type outer struct{ *trace }

type lener interface{ Len() int }

//lean:requires o.trace != nil && o.trace.stack != nil
func Outer(o outer) int { return o.Len() }

//lean:ensures true
func IsLener(x any) bool { _, ok := x.(lener); return ok }

//lean:ensures true
func Trace() bool { return IsLener(trace{}) }
