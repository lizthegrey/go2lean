// Package given gives its caller functions of package give that write their argument
// (issue #1393).
package given

import (
	"sync"
	"unseencodedep/give"
)

//lean:trusted
func Named() func([]byte) { return give.Fill }

//lean:trusted
func Result() func([]byte) { return give.Left() }

//lean:trusted
func Argument(g func(func([]byte))) { give.Run(g) }

//lean:trusted
func Variable() func([]byte) { return give.Var }

//lean:trusted
func Hidden() func([]byte) { return give.Hidden() }

//lean:trusted
func Chain() func([]byte) { return give.Chain() }

// F gives 7 in Go.
//
//lean:may_panic
//lean:ensures r == 0
func F() (r byte) {
	b := []byte{0}
	f := Result()
	f(b)
	return b[0]
}

//lean:trusted
func Element() func([]byte) { return give.Tab[0] }

//lean:trusted
func Array() func([]byte) { return give.Arr[0] }

//lean:trusted
func Field() func([]byte) { return give.St.F }

//lean:trusted
func Assert() func([]byte) { return give.Any.(func([]byte)) }

//lean:trusted
func Switch() func([]byte) {
	switch f := give.Any.(type) {
	case func([]byte):
		return f
	}
	return nil
}

//lean:trusted
func Range() (g func([]byte)) {
	for _, f := range give.Tab {
		g = f
	}
	return g
}

//lean:trusted
func Instance() func([]byte) { return give.As[func([]byte)](give.Any) }

//lean:trusted
func Generic[T any]() T { return give.As[T](give.Any) }

// Twice and Via give the function of Generic.
//
//lean:trusted
func Twice() func([]byte) { return Generic[func([]byte)]() }

func Via[T any]() T { return Generic[T]() }

//lean:may_panic
//lean:ensures true
func Calls() {
	_ = Generic[int]()
	_ = Generic[func([]byte)]()
	_ = Via[func([]byte)]()
}

//lean:trusted
func Once() func([]byte) { return sync.OnceValue(give.Make)() }

//lean:trusted
func Behind() func([]byte) {
	var h give.Hook
	give.Put(give.Hooks{P: &h})
	return h.F
}

//lean:trusted
func Bound() func([]byte) {
	var h give.Hook
	give.Run2(&h)
	return h.F
}

//lean:trusted
func Kept() func([]byte) {
	var h give.Hook
	give.Reg.Add(&h)
	give.FillReg()
	return h.F
}

//lean:trusted
func Called() func([]byte) { return give.Make() }

//lean:trusted
func Boxed() func([]byte) { return give.Unbox() }
