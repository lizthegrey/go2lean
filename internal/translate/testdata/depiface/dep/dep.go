// Package dep has interfaces with methods that call code of its importer.
package dep

import (
	"encoding/json"
	"io"
	"os/exec"
)

type Shower interface{ Show() string }

type s struct{ x any }

//lean:trusted
func (a s) Show() string { b, _ := json.Marshal(a.x); return string(b) }

//lean:trusted
func Mk(x any) Shower { return s{x} }

// S calls the methods of an interface in a field.
type S struct{ Shower }

type e struct{ x any }

//lean:trusted
func (a e) Error() string { b, _ := json.Marshal(a.x); return string(b) }

//lean:trusted
func MkErr(x any) error { return e{x} }

type Taker interface{ Take(x any) }

type taker struct{}

//lean:trusted
func (taker) Take(x any) { json.Unmarshal([]byte(`{"N":1}`), x) }

//lean:trusted
func MkTaker() Taker { return taker{} }

// Decoder has a value of the library.
type Decoder interface{ Decode(x any) error }

//lean:trusted
func Dec(r io.Reader) Decoder { return json.NewDecoder(r) }

type Runner interface{ Run() error }

//lean:trusted
func Cmd(w io.Writer) Runner { return &exec.Cmd{Path: "/bin/echo", Stdout: w} }
