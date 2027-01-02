// Package pausenamed gives a function that acquires a mutex (issue #1640).
package pausenamed

import "sync"

var mu sync.Mutex

func pause(string) error { mu.Unlock(); mu.Lock(); return nil }

func Get() func(string) error { return pause }
