// Package use gives a value with a MarshalJSON or a MarshalText that has an effect to
// package enc: the model of the call does not show the effect (issue #1667).
package use

import (
	"time"

	"example.com/crossmethods/enc"
)

var N int

type Bad struct{ X int }

func (Bad) Error() string                { return "" }
func (Bad) MarshalJSON() ([]byte, error) { N++; return []byte("1"), nil }

// Reads gives another text after a write of N.
type Reads struct{ X int }

func (Reads) MarshalText() ([]byte, error) {
	if N > 0 {
		return []byte("1"), nil
	}
	return nil, nil
}

type Input struct{ X int }

func (Input) MarshalText() ([]byte, error) {
	if time.Now().Unix() > 0 {
		return []byte("1"), nil
	}
	return nil, nil
}

type Outer struct{ Bs []map[string]Bad }

type Emb struct{ Bad }

type Writes struct{ X int }

func (w *Writes) MarshalJSON() ([]byte, error) { w.X++; return []byte("1"), nil }

func Error() int { N = 0; enc.Err(Bad{}); return N }

func Passed() int { N = 0; enc.Pass(Bad{}); return N }

func Generic() int { N = 0; enc.Do(Bad{}); return N }

func Inside() int { N = 0; enc.Do(Outer{}); return N }

func Embedded() int { N = 0; enc.Do(Emb{}); return N }

func Read() { enc.Do(Reads{}) }

func Env() { enc.Do(Input{}) }

func EnvXML() { enc.XML(Input{}) }

func JSONAsXML() int { N = 0; enc.XML(Bad{}); return N }

func Receiver(w Writes) int { enc.Do(&w); return w.X }

func Field(e error) int { enc.Holder{E: e}.Enc(); return N }

// The value of a variable of the package.
var Value = enc.Value(Bad{})

// The type argument is only in the signature.
func Sig(b enc.Box[Bad]) { b.Enc() }

func Interface() int { N = 0; enc.Each(Bad{}); return N }

// The type enc.Box[Bad] is written nowhere.
func Made() int { N = 0; enc.Mk(Bad{}).Out(); return N }

func Kept() int { N = 0; b := enc.Mk(Bad{}); b.Out(); return N }

func Tagged() int { N = 0; enc.MkTag(Bad{}).Out(); return N }

func Nested() int { N = 0; enc.MkHas(Bad{}).H.Out(); return N }
