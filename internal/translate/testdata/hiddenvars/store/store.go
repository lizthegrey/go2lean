// Package store has package-level variables. go2lean refuses buf, Total and Mode, so
// they are in no model.
package store

import (
	"bytes"
	"strconv"
)

// Count is in the state.
var Count int

func Inc() { Count++ }

func Get() int { return Count }

var buf bytes.Buffer

func Len() int { return buf.Len() }

func Add() { buf.WriteString("x") }

// Total is a variable that an importer can read.
var Total [][]int

func Raise() { Total = [][]int{{1}} }

// Mode is a variable that an importer can read.
var Mode any

func SetMode(m any) { Mode = m }

// Size is the length of buf in JSON.
type Size struct{}

func (Size) MarshalJSON() ([]byte, error) { return []byte(strconv.Itoa(buf.Len())), nil }
