package main

import (
	"context"

	"example.com/syscontextfile/app"
)

func main() {
	println(context.Canceled == nil)
	app.System()
}
