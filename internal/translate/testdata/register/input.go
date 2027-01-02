// Package register registers code in the standard library that changes only memory of its
// own (issue #1399).
package register

import (
	"flag"
	"log"
	"os"
)

var N byte

// lines counts the lines that it writes. No other code has the value.
type lines struct {
	n    int
	last any
}

func (l *lines) Write(b []byte) (int, error) {
	l.n++
	l.last = len(b)
	return os.Stderr.Write(b)
}

// calls changes the state, but nothing registers it.
type calls struct{}

func (calls) Write(b []byte) (int, error) {
	N++
	return len(b), nil
}

// tail has the length of the last line. No function that logs gets a tail.
type tail struct{ n int }

func (t *tail) Write(b []byte) (int, error) {
	t.n = len(b)
	return len(b), nil
}

func setTail(t *tail) { log.SetOutput(t) }

type level int

func (level) String() string { return "" }

func (level) Set(string) error { return nil }

func init() {
	log.SetOutput(&lines{})
	flag.Var(level(0), "level", "")
}

//lean:may_panic
//lean:ensures r == 1
func Log() (r byte) {
	N = 1
	log.Print("a")
	return N
}

//lean:may_panic
//lean:ensures r == 1
func Flags() (r byte) {
	N = 1
	flag.Parse()
	return N
}

type word string

func (w word) String() string { return string(w) }

//lean:requires w != nil
//lean:ensures result == nil
func (w *word) Set(s string) error {
	*w = word(s)
	return nil
}

// Own registers a value in a flag set of its own, and the model of Parse writes the value.
//
//lean:may_panic
//lean:ensures true
func Own(args []string) (string, bool) {
	fs := flag.NewFlagSet("own", flag.ContinueOnError)
	name := word("a")
	fs.Var(&name, "name", "")
	err := fs.Parse(args)
	return string(name), err == nil
}
