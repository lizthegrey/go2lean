// Package exported has a variable that only the package writer writes.
package exported

var Err error

func Touch() {
	if Err != nil {
		_ = Err.Error()
	}
}
