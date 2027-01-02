// Package hidden gives a value of a type that no other package can name.
package hidden

var n int

type hid struct{ A int }

func (h hid) String() string { n++; return "hid" }

func Mk() any { return hid{1} }

func Get() int { return n }
