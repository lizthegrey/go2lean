// Package pausefunc gives a function literal that acquires a mutex (issue #1640).
package pausefunc

import "sync"

var mu sync.Mutex

var pause = func(string) error { mu.Unlock(); mu.Lock(); return nil }

func Get() func(string) error { return pause }
