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
type lines struct{ n int }

func (l *lines) Write(b []byte) (int, error) {
	l.n++
	return os.Stderr.Write(b)
}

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
