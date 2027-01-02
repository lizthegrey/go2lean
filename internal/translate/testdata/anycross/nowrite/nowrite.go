// Package nowrite uses an any of another package and does not write the type.
package nowrite

import "example.com/anycross/shapes"

func Is(n int) bool { _, ok := shapes.Give(n).(shapes.Circle); return ok }

func Which(n int) int {
	switch shapes.Give(n).(type) {
	case shapes.Circle:
		return 1
	}
	return 0
}
