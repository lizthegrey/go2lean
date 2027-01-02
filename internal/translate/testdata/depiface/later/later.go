// Package later is package give with a value that package keeps runs in a later call.
package later

import (
	"os/exec"

	"example.com/depiface/keeps"
)

var N int

type W struct{}

func (W) Write(b []byte) (int, error) { N++; return len(b), nil }

//lean:trusted
//lean:ensures true
func Later() { keeps.Set(&exec.Cmd{Path: "/bin/echo", Stdout: W{}}); keeps.Go() }

//lean:trusted
//lean:ensures true
func Hook() { keeps.Set(&exec.Cmd{Path: "/bin/echo", Stdout: W{}}); keeps.Hook() }

//lean:trusted
//lean:ensures true
func Error() { keeps.Set(&exec.Cmd{Path: "/bin/echo", Stdout: W{}}); _ = keeps.Err().Error() }
