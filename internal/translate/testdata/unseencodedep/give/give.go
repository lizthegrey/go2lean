// Package give runs and gives function values for packages mem and memok.
package give

// Call gives b to f.
func Call(f func([]byte), b []byte) {
	if f != nil {
		f(b)
	}
}

// Get gives a function that writes its argument.
//
//lean:trusted
func Get() func([]byte) { return func(s []byte) { s[0] = 7 } }
