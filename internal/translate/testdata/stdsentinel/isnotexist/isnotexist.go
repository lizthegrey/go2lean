// Package isnotexist uses os.IsNotExist, which gives no error and compares with
// os.ErrNotExist.
package isnotexist

import "os"

//lean:ensures !result
func Missing() bool { return os.IsNotExist(nil) }
