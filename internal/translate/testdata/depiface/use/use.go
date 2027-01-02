// Package use calls methods of the interfaces of package dep in trusted functions. The state
// can change in each one but Quiet (issues #1713 and #1718).
package use

import (
	"encoding/json"
	"os/exec"
	"strings"

	"example.com/depiface/dep"
)

var N int

type J int

func (J) MarshalJSON() ([]byte, error) { N++; return []byte("1"), nil }

type W struct{}

func (W) Write(b []byte) (int, error) { N++; return len(b), nil }

//lean:heap
type Node struct{ N int }

//lean:trusted
//lean:ensures true
func Direct() { _ = dep.Mk(J(1)).Show() }

//lean:trusted
//lean:ensures true
func Value() { f := dep.Mk(J(1)).Show; _ = f() }

//lean:trusted
//lean:ensures true
func Error() { _ = dep.MkErr(J(1)).Error() }

//lean:trusted
//lean:ensures true
func Take(p *Node) { dep.MkTaker().Take(p) }

//lean:trusted
//lean:ensures true
func Decode(p *Node) { dep.Dec(strings.NewReader(`{"N":1}`)).Decode(p) }

//lean:trusted
//lean:ensures true
func Run() { _ = dep.Cmd(W{}).Run() }

//lean:trusted
//lean:ensures true
func RunValue() { f := dep.Cmd(W{}).Run; _ = f() }

// The method value of a type of the library.
//
//lean:trusted
//lean:ensures true
func LibraryValue() { f := (&exec.Cmd{Path: "/bin/echo", Stdout: W{}}).Run; _ = f() }

type decoder interface{ Decode(x any) error }

// The interface is of this package, and the value of the library.
//
//lean:trusted
//lean:ensures true
func Own(p *Node) {
	var d decoder = json.NewDecoder(strings.NewReader(`{"N":1}`))
	d.Decode(p)
}

//lean:trusted
//lean:ensures true
func Quiet(n int) { _ = n + 1 }
