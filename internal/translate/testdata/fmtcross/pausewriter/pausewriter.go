// Package pausewriter gives the logger a writer that acquires a mutex (issue #1640).
package pausewriter

import (
	"flag"
	"log"
	"sync"
)

var mu sync.Mutex

type writer struct{}

func (writer) Write(b []byte) (int, error) { mu.Unlock(); mu.Lock(); return len(b), nil }

func init() {
	log.SetOutput(writer{})
	flag.Func("x", "", get())
}

// get gives a function that go2lean does not follow.
func get() func(string) error {
	return func(string) error { mu.Unlock(); mu.Lock(); return nil }
}
