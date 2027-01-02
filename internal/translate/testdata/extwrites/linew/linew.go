//line ../line/z.go:1
package main

import "example.com/extwrites/line"

func init() { line.Limit = 20 }

func main() { println(line.Get()) }
