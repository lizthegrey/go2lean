// Package writernil compares an io.Writer with nil: the comparison is an input
// (Std.writerIsNil), as the model does not know if a writer is nil (Kit
// internal/terminal.go).
package writernil

import (
	"fmt"
	"io"
	"os"
	"sync"
)

//lean:ensures true
func Nil(w io.Writer) bool { return w == nil }

//lean:ensures true
func Reversed(w io.Writer) bool { return nil != w }

// Two comparisons are two inputs.
//
//lean:ensures true
func Twice(w io.Writer) bool { return (w == nil) == (nil == w) }

//lean:ensures n > 0 ==> result
func Or(w io.Writer, n int) bool { return n > 0 || w == nil }

// A write that can panic.
//
//lean:may_panic
//lean:ensures true
func Print(w io.Writer, s string) int {
	if w == nil {
		return 0
	}
	n, _ := fmt.Fprintf(w, "%s\n", s)
	return n
}

// A write to a writer that is nil panics in Go.
//
//lean:may_panic
//lean:ensures true
func NilWrite(w io.Writer) {
	if w == nil {
		_, _ = io.WriteString(w, "x")
	}
}

// The condition of a loop: the invariant does not have it.
//
//lean:ensures true
func Loop(w io.Writer) int {
	n := 0
	//lean:invariant n >= 0
	//lean:decreases 3 - n
	for n < 3 && w != nil {
		n++
	}
	return n
}

// A case of a switch with no tag.
//
//lean:ensures result == 1 || result == 2 || result == 3
func Case(w io.Writer, b bool) int {
	switch {
	case b:
		return 1
	case w == nil:
		return 2
	}
	return 3
}

var out io.Writer = os.Stderr

var mu sync.Mutex

// A variable of the package and a deferred unlock, as in Kit.
//
//lean:may_panic
//lean:ensures true
func Bell(on bool) {
	mu.Lock()
	defer mu.Unlock()
	if out == nil || !on {
		return
	}
	_, _ = io.WriteString(out, "\a")
}

// A caller of an input runs in GoIO too.
//
//lean:ensures result == 1 || result == 2
func Calls(w io.Writer) int {
	if Nil(w) {
		return 1
	}
	return 2
}

// run-diff calls it: it has no writer as a parameter.
//
//lean:ensures n > 3 ==> result
func Package(n int) bool { return out == nil || n > 3 }
