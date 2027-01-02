// Package fmtstringargreject gives fmt values whose String method the model does not call.
package fmtstringargreject

import "fmt"

const names = "abc"

// fmt recovers the panic of String(9) and prints it.
type panics uint8

//lean:may_panic
func (p panics) String() string { return names[p : p+1] }

//lean:may_panic
//lean:ensures false
func Panics() string { return fmt.Sprintf("%s", panics(9)) }

type needs uint8

//lean:requires n < 3
func (n needs) String() string { return names[n : n+1] }

//lean:may_panic
//lean:ensures false
func Needs() string { return fmt.Sprintf("%s", needs(9)) }

var count int

type counts uint8

func (c counts) String() string {
	count++
	return "x"
}

//lean:ensures true
func Counts() string { return fmt.Sprintf("%s %d", counts(1), count) }

// fmt calls String after set.
type list []byte

func (l list) String() string {
	if len(l) > 0 && l[0] == 1 {
		return "one"
	}
	return "no"
}

func set(b []byte) int {
	b[0] = 2
	return 1
}

//lean:ensures true
func Late() string {
	l := list{1}
	return fmt.Sprintf("%s %d", l, set(l))
}

// fmt does not call the method of a pointer for a copy.
type pointer uint8

func (p *pointer) String() string { return "pointer" }

//lean:ensures true
func Pointer() string {
	p := pointer(1)
	return fmt.Sprintf("%v", p)
}

// fmt calls Error.
type both uint8

func (b both) String() string { return "string" }

func (b both) Error() string { return "error" }

//lean:ensures true
func Both() string { return fmt.Sprintf("%s", both(1)) }

type plain uint8

func (p plain) String() string { return "plain" }

//lean:ensures true
func Sharp(p plain) string { return fmt.Sprintf("%#v", p) }

//lean:ensures true
func Space(p plain) string { return fmt.Sprint(p, p) }
