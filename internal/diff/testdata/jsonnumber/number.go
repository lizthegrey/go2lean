package jsonnumber

import "encoding/json"

//lean:ensures true
func Integer(s string) (int64, bool) {
	x, err := json.Number(s).Int64()
	return x, err == nil
}

//lean:ensures true
func Overflow() (int64, bool) {
	x, err := json.Number("-9223372036854775809").Int64()
	return x, err == nil
}

//lean:ensures true
func Decimal() (int64, bool) {
	x, err := json.Number("012").Int64()
	return x, err == nil
}

//lean:ensures true
func Floating(s string) (float64, bool) {
	x, err := json.Number(s).Float64()
	return x, err == nil
}
