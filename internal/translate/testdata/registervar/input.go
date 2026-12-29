// Package registervar registers the value of a package-level variable that only functions
// with no contract use (issue #1399).
package registervar

import "log"

type tail struct{ n int }

func (t *tail) Write(b []byte) (int, error) {
	t.n = len(b)
	return len(b), nil
}

var last = &tail{}

func init() { log.SetOutput(last) }

func reset() {
	if last != nil {
		last.n = 0
	}
}

//lean:ensures true
func Log() { log.Print("a") }
