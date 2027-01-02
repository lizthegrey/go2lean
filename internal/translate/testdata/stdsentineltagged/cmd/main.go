package main

import (
	_ "example.com/mid"

	"example.com/stdsentineltagged/app"
)

func main() { println(app.IsNil()) }
