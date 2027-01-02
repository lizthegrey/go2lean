// Package contract has the name of an error variable only in a contract.
package contract

import "io"

var _ io.Reader

//lean:ensures result && err == nil ==> err != io.EOF
func IsNil(err error) bool { return err == nil }
