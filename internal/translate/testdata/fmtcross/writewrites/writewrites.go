// Package writewrites gives package depwrite a Write that writes its argument (issue #911): the
// model of Copy gives the new value of b.
package writewrites

import "example.com/fmtcross/depwrite"

type sink struct{}

func (sink) Write(b []byte) (int, error) { b[0] = 7; return len(b), nil }

//lean:trusted
func Copy(b []byte) { depwrite.Copy(sink{}, b) }
