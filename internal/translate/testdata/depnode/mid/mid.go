// Package mid gives a node of lib to its importers.
package mid

import "example.com/depnode/lib"

type Box struct{ L lib.List }

func Make() Box { return Box{lib.NewList()} }
