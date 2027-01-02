package main

import (
	"errors"
	"os/exec"
	"strings"
	"testing"
)

// TestKilledHint runs commands that end in the ways of a killed command: by the
// signal, and with the exit status that a parent such as lake gives for it.
func TestKilledHint(t *testing.T) {
	if _, err := exec.LookPath("sh"); err != nil {
		t.Skip("no sh")
	}
	for script, want := range map[string]bool{"kill -9 $$": true, "exit 137": true, "exit 1": false} {
		err := exec.Command("sh", "-c", script).Run()
		if got := strings.Contains(killedHint(err), "memory"); got != want {
			t.Errorf("%s (%v): the hint of memory is %v, want %v", script, err, got, want)
		}
	}
	if h := killedHint(errors.New("exit status 137")); h != "" {
		t.Errorf("a hint for an error that is not of a command: %q", h)
	}
}
