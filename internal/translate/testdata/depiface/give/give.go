// Package give gives a value of the library to package runs, which calls a method of it and
// does not see its type. The state can change in each function but Quiet (issue #1718).
package give

import (
	"encoding/json"
	"os/exec"
	"strings"

	"example.com/depiface/cmds"
	"example.com/depiface/runs"
)

var N int

type W struct{}

func (W) Write(b []byte) (int, error) { N++; return len(b), nil }

//lean:heap
type Node struct{ N int }

type Err struct{ X int }

func (Err) Error() string { return "err" }

//lean:trusted
//lean:ensures true
func Give() { runs.Go(&exec.Cmd{Path: "/bin/echo", Stdout: W{}}) }

//lean:trusted
//lean:ensures true
func Through() { runs.Go(cmds.Cmd(W{})) }

//lean:trusted
//lean:ensures true
func Decode(p *Node) { runs.Dec(json.NewDecoder(strings.NewReader(`{"N":1}`)), p) }

//lean:trusted
//lean:ensures true
func Quiet() { _ = runs.Text(Err{1}) }
