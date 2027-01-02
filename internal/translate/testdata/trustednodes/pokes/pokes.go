// Package pokes writes what an any has in it.
package pokes

import "encoding/json"

func Poke(b []byte, x any) { _ = json.Unmarshal(b, x) }

// Len only looks at b.
func Len(b []byte, x any) int { return len(b) }
