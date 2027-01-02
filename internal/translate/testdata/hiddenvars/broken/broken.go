// Package broken has no model: its own trusted function writes buf. Nothing changes names.
package broken

import "bytes"

var buf bytes.Buffer

//lean:trusted
//lean:ensures true
func Add() { buf.WriteString("x") }

var names = map[int]string{1: "one"}

func Name(i int) string { return names[i] }
