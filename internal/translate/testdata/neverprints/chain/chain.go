// Package chain calls package lib, which it hides from its importer.
package chain

import "example.com/neverprints/lib"

func Show(x any) string { return lib.Pass(x) }

func Size(x any) int { return lib.Size(x) }
