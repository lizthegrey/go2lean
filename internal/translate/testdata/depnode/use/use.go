// Package use has values with a node of another package in them. The model would have the node
// as a value, with no write of its package (issue #1785).
package use

import (
	"example.com/depnode/lib"
	"example.com/depnode/mid"
)

// Param has a proof of its contract with a node that is a value, and it returns 7 in Go.
//
//lean:requires n != nil
//lean:ensures result == 5
func Param(n *lib.Node) int {
	n.V = 5
	lib.Bump()
	return n.V
}

//lean:ensures true
func Local() int {
	n := lib.New(1)
	lib.Bump()
	return n.V
}

//lean:ensures true
func Drop() int { lib.New(1); return 1 }

//lean:ensures true
func Value() int { var n lib.Node; return n.V }

//lean:may_panic
//lean:ensures true
func Field(l lib.List) int { return l.Head.V }

//lean:may_panic
//lean:ensures true
func Promoted(e lib.Embeds) int { return e.V }

//lean:may_panic
//lean:ensures true
func Far() int { return mid.Make().L.Head.V }

//lean:ensures true
func Slice(ns []*lib.Node) int { return len(ns) }

//lean:ensures true
func Func(f func(*lib.Node) int) int { return 1 }

func id[T any](x T) T { return x }

//lean:ensures true
func Generic() int { id(lib.New(1)); return 1 }

type own struct{ n *lib.Node }

//lean:ensures true
func Own(o own) int { return 1 }

//lean:ensures true
func Lit() int { return func() int { return lib.New(1).V }() }

//lean:trusted
//lean:ensures true
func Trusted(n *lib.Node) int { return n.V }

var root *lib.Node

//lean:ensures true
func Global() bool { return root == nil }

//lean:ensures true
func Any(l lib.List) any { return l }

//lean:ensures true
func TypeArg() bool { o := lib.Opt[*lib.Node]{}; return o.Set }

// mk is a local variable, so its type is only in the body.
//
//lean:ensures true
func Result() bool { mk := lib.New; return mk == nil }

//lean:ensures true
func Method(e lib.Embeds) int { return e.Get() }
