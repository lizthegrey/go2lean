// Package heapnamereflect has trusted functions that give a node with a slice to reflect
// (issue #1095).
package heapnamereflect

import "reflect"

//lean:heap
type P struct {
	n  int
	b  [4]byte
	bb []byte
}

// The code can put the slice of ys in the node, or the slice of a node in another one.

//lean:trusted
//lean:ensures true
func set(p *P, ys []byte) { reflect.ValueOf(p).Elem().Field(2).Set(reflect.ValueOf(ys)) }

//lean:trusted
//lean:ensures true
func link(p, q *P) {
	f := reflect.ValueOf(p).Elem()
	f.Field(2).Set(reflect.ValueOf(q).Elem().Field(2))
}

// Also a read of the node through reflect is an error, if the node has a slice.
//
//lean:trusted
//lean:ensures true
func readOnly(p *P) int { return int(reflect.ValueOf(p).Elem().Field(0).Int()) }
