package liberrscontract

import "os/exec"

// The model of *exec.ExitError has no Stderr.
//
//lean:ensures len(e.Stderr) == 0
func Contract(e *exec.ExitError) bool { return e == nil }
