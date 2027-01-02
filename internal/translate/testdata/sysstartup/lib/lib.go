// Package lib waits in an init function.
package lib

func init() { select {} }
