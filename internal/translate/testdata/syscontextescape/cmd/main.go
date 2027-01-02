package main

import (
	c "context"

	"example.com/syscontextescape/app"
)

func init() { c.Canceled = nil }

func main() { app.System() }
