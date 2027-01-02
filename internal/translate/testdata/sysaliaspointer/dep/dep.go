package dep

import "sync"

type T struct{ X int }

type P = *T

type M = *sync.Mutex
