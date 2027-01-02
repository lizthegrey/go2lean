// Package trustrecover calls the functions of package deprecover (issue #1419).
package trustrecover

import "example.com/fmtcross/deprecover"

//lean:trusted
func Run(f func()) { deprecover.Run(f) }

// Read is no error.
//
//lean:trusted
func Read(f func()) string { return deprecover.Read(f) }
