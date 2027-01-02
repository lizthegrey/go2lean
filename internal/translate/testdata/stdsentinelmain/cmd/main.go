package main

import (
	_ "example.com/other"

	"example.com/stdsentinelmain/app"
)

func main() { println(app.IsNil()) }
