// Package cmds gives a value of the library in its interface.
package cmds

import (
	"io"
	"os/exec"
)

type Runner interface{ Run() error }

//lean:trusted
func Cmd(w io.Writer) Runner { return &exec.Cmd{Path: "/bin/echo", Stdout: w} }
