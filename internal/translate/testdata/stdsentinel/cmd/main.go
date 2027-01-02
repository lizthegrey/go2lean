package main

import (
	"example.com/stdsentinel/contract"
	"example.com/stdsentinel/imp"
	"example.com/stdsentinel/isnotexist"
	"example.com/stdsentinel/none"
	"example.com/stdsentinel/read"
	"example.com/stdsentinel/scan"
)

func main() {
	println(imp.IsNil(), read.Fails(), contract.IsNil(nil), none.Wrap(1) != nil, isnotexist.Missing(), scan.Scans("a"))
}
