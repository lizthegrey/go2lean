package main

import c "context"

func init() {
	p := &c.Canceled
	*p = nil
}
