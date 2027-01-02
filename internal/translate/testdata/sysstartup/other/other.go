// Package other waits in an init function.
package other

func init() { select {} }
