// Package ok gives values to package enc whose methods have no effect, or are not called.
package ok

import "example.com/crossmethods/enc"

var N int

type Pure struct{ X int }

func (Pure) Error() string                { return "" }
func (Pure) MarshalJSON() ([]byte, error) { return []byte("1"), nil }

type Bad struct{ X int }

func (Bad) Error() string                { return "" }
func (Bad) MarshalJSON() ([]byte, error) { N++; return []byte("1"), nil }

// Other has an effect in a method that no function of package enc calls.
type Other struct{ X int }

func (Other) Error() string { return "" }
func (Other) Count() int    { N++; return N }

func Quiet() { enc.Quiet(Bad{}) }

func Marshal() { enc.Do(Pure{}) }

func Count() { enc.Do(Other{}) }

func Set(n int) { N = n }

// Wrapped has the call in a trusted function of this package: its model shows that N can
// change.
//
//lean:trusted
//lean:ensures true
func Wrapped() { enc.Err(Bad{}) }

func Uses() int { N = 0; Wrapped(); return N }

type Sized struct{ X int }

func (Sized) Size() int { N++; return N }

func Shown() int { return enc.Big(Sized{1}) }
