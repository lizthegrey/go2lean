// Package fmtstringarg gives fmt values that it prints with their String method.
package fmtstringarg

import "fmt"

type state uint8

const open state = 1

const names = "newopenend"

// String can panic for no value: its contract says so.
func (s state) String() string {
	switch {
	case s == 0:
		return names[:3]
	case s == open:
		return names[3:7]
	case s < 3:
		return names[7:]
	}
	return "?"
}

type frame struct{ state state }

//lean:requires f != nil
//lean:ensures result != nil
func (f *frame) fail(err error) error { return fmt.Errorf("%w [%s]", err, f.state) }

//lean:ensures result == "state open, 7"
func constant() string { return fmt.Sprintf("state %v, %d", open, 7) }

type pair struct{ a, b int }

func (p pair) String() string {
	if p.a < p.b {
		return "less"
	}
	return "not less"
}

//lean:ensures p.a < p.b ==> result == "less open"
func order(p pair) string { return fmt.Sprintf("%s %s", p, next(0)) }

func next(s state) state { return s + 1 }

//lean:ensures true
func quoted(s state) string { return fmt.Sprintf("%q %-8s", s, s) }
