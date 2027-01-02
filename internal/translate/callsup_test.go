package translate

import (
	"strings"
	"testing"
)

// TestWriteCallsUp: a write through a local that the check does not follow counts for each function
// that calls the one with the write, also over more than one call (issue #2017).
func TestWriteCallsUp(t *testing.T) {
	const head = `package p

type I struct{ a []int }

type T struct {
	a []int
	n int
	p *I
}

func (t *T) g(y int) int { q := t.a; t.a = nil; q[0] = y; return q[0] }

func (t *T) gp(y int) int { q := t.p; t.p = nil; q.a[0] = y; return q.a[0] }

func (t *T) field(y int) int { t.n = y; return y }

func one(t *T, y int) int { return t.g(y) }

func two(t *T, y int) int { return one(t, y) }

func three(t *T, y int) int { if y > 0 { return two(t, y) }; return 0 }

func oneP(t *T, y int) int { return t.gp(y) }

func oneField(t *T, y int) int { return t.field(y) }

`
	for _, tc := range []struct {
		name, call, v string
		want          bool
	}{
		{"the write", "t.g(y)", "t.a", true},
		{"one call up", "one(t, y)", "t.a", true},
		{"two calls up", "two(t, y)", "t.a", true},
		{"three calls up", "three(t, y)", "t.a", true},
		{"a pointer", "oneP(t, y)", "t.p.a", true},
		{"only a field", "oneField(t, y)", "t.a", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			code := head + "func (t *T) old(y int) (v []int) { v = " + tc.v + "; " + tc.call + "; return }\n"
			_, err := Sources(map[string][]byte{"p.go": []byte(code)}, Options{})
			if got := err != nil && strings.Contains(err.Error(), "a write to memory that has a second name, v"); got != tc.want || err != nil && !tc.want {
				t.Errorf("the error is %v, want one of v: %v", err, tc.want)
			}
		})
	}
}
