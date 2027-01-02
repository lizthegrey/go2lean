package appendiface

import (
	"errors"
	"fmt"
)

type T struct{ n int }

func (t *T) Error() string { return "t" }

// An append to a slice of an interface type: each value becomes a case of the
// interface, as for an assignment.
func Any(s string, n int, k int) string {
	var args []any
	args = append(args, s)
	args = append(args, n, nil, len(args))
	//lean:decreases 3 - i
	for i := 0; i < 3; i++ {
		args = append(args, i+k)
	}
	return fmt.Sprintf("%v", args...)
}

func Errs(n int) int {
	var es []error
	es = append(es, &T{n})
	es = append(es, errors.New("x"), nil)
	return len(es)
}

type B struct{ xs []any }

func Field(s string) int {
	var b B
	b.xs = append(b.xs, s, nil, 2)
	return len(b.xs)
}

func Move(s string) []any {
	a := []any{1}
	b := append(a, s)
	return b
}
