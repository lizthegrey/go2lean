// Package dep has an alias of a pointer type.
package dep

import "sync/atomic"

type T struct{ X, Y int }

type P = *T

type I = *int

type Counter = *atomic.Int32

type Flag = *atomic.Bool
