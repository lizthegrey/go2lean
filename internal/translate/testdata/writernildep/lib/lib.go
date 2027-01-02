// Package lib has a struct with a writer in it.
package lib

import "io"

type Out struct{ W io.Writer }
