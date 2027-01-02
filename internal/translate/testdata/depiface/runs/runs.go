// Package runs calls methods of its own interfaces. It does not see what its importer
// puts in them.
package runs

import "encoding/json"

type Runner interface{ Run() error }

//lean:trusted
func Go(x Runner) { _ = x.Run() }

type Decoder interface{ Decode(x any) error }

//lean:trusted
func Dec(d Decoder, x any) { _ = d.Decode(x) }

// Text calls only Error.
//
//lean:trusted
func Text(e error) string { return e.Error() }

// JSON gives the value to the library, which calls only methods such as MarshalJSON.
//
//lean:trusted
func JSON(x any) string { b, _ := json.Marshal(x); return string(b) }
