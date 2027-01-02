// Package writer writes the variable of the package exported.
package writer

import "example.com/outsidevar/exported"

func Set(e error) { exported.Err = e }
