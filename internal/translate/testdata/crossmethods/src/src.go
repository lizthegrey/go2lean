// Package src has a type with an effect that package enc does not see.
package src

var n int

type Bad struct{ X int }

func (Bad) Error() string                { return "" }
func (Bad) MarshalJSON() ([]byte, error) { n++; return []byte("1"), nil }

func Mk() error { return Bad{} }

func Get() int { return n }
