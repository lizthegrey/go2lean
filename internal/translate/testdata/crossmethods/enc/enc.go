// Package enc gives values to functions of the library that call their methods.
package enc

import (
	"encoding/json"
	"encoding/xml"
)

//lean:trusted
//lean:ensures true
func Err(x error) { json.Marshal(x) }

//lean:trusted
//lean:ensures true
func Do[T any](x T) { json.Marshal(x) }

//lean:trusted
//lean:ensures true
func XML[T any](x T) { xml.Marshal(x) }

// Pass is not trusted, and calls one that is.
func Pass(x error) { Err(x) }

// Quiet calls no method.
//
//lean:trusted
//lean:ensures true
func Quiet(x error) {}

type Holder struct{ E error }

//lean:trusted
//lean:ensures true
func (h Holder) Enc() { json.Marshal(h.E) }

//lean:trusted
//lean:ensures true
func Value(x error) int { json.Marshal(x); return 1 }

type Box[T any] struct{ V T }

//lean:trusted
//lean:ensures true
func (b Box[T]) Enc() { json.Marshal(b.V) }

type Runner interface{ Run(x error) }

type R struct{}

// Run is trusted, and Each calls it through an interface.
//
//lean:trusted
//lean:ensures true
func (R) Run(x error) { json.Marshal(x) }

func Each(x error) { var r Runner = R{}; r.Run(x) }

type Sizer interface{ Size() int }

type Sz struct{}

func (Sz) Size() int { return 1 }

// Big is not trusted: its model shows each Size that it calls.
func Big[T any](x T) int { var s Sizer = Sz{}; return s.Size() }

// Mk calls no method, and Out calls one through Do.
func Mk[T any](x T) Box[T] { return Box[T]{x} }

func (b Box[T]) Out() { Do(b.V) }

// Tag has no value of its type argument, and its method makes one.
type Tag[T any] struct{ n int }

func MkTag[T any](x T) Tag[T] { return Tag[T]{1} }

//lean:trusted
//lean:ensures true
func (g Tag[T]) Out() { var x T; json.Marshal(x) }

type HasTag[T any] struct{ H Tag[T] }

func MkHas[T any](x T) HasTag[T] { return HasTag[T]{MkTag(x)} }
