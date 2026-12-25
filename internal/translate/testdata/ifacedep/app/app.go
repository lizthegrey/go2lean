// Package app gives package lib an error that implements lib.Coder. The error
// type of lib is an unknown type here: only the types of this package are in
// the list of the model.
package app

import "example.com/ifacedep/lib"

type CodeErr struct{ C int }

func (e CodeErr) Error() string { return "code" }
func (e CodeErr) Code() int     { return e.C }

func Run() bool { return lib.IsCoder(CodeErr{C: 3}) }

func Other(x any) bool {
	_, ok := x.(interface{ Name() int })
	return ok
}
