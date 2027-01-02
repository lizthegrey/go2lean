// Package encode gives a value to the library.
package encode

import "encoding/json"

//lean:trusted
//lean:ensures true
func Len(v any) int {
	b, _ := json.Marshal(v)
	return len(b)
}
