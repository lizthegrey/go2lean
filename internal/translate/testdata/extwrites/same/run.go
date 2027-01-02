//go:build ignore

package main

import "example.com/extwrites/same"

func init() { same.Limit = 20 }

func main() { println(same.Get()) }
