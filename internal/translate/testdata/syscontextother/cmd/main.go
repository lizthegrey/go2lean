package main

import (
	"example.com/syscontextother/app"
	"example.com/syscontextother/context"
)

func init() { context.Canceled = nil }

func main() { app.System() }
