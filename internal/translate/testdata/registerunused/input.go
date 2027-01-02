// Package registerunused registers code that changes what only functions with no contract
// use (issue #1399). Such a function has a model too, and a proof that it does not panic.
package registerunused

import (
	"flag"
	"log"
)

type tail struct{ n int }

func (t *tail) Write(b []byte) (int, error) {
	t.n = len(b)
	return len(b), nil
}

func setTail(t *tail) { log.SetOutput(t) }

// clear panics in Go.
func clear(t *tail) {
	if t == nil {
		return
	}
	t.n = 0
	Log()
	if t.n != 0 {
		panic("n")
	}
}

//lean:ensures true
func Log() { log.Print("a") }

var set int

type value struct{}

func (value) String() string { return "" }

func (value) Set(string) error { set++; return nil }

func init() { flag.Var(value{}, "v", "") }

func reset() { set = 0 }

// Flags has a model that does not change set.
//
//lean:ensures true
func Flags() { flag.Parse() }
