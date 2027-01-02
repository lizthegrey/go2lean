// Package anynowrite uses an any of another package and does not write the type.
package anynowrite

import "example.com/multipkg/anydep"

func Is(n int) bool { _, ok := anydep.Give(n).(anydep.P); return ok }

func Which(n int) int {
	switch v := anydep.Give(n).(type) {
	case anydep.Kind:
		return 10 + int(v)
	case anydep.P:
		return v.X
	}
	return 0
}
