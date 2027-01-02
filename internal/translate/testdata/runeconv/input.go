package runeconv

// string(x) of an integer of more than 16 bits that is not a rune: go vet
// warns, and go2lean rejects it.
func FromInt(n int) string { return string(rune(n)) + string(n) }

// These are permitted.
func Ok(s string, r rune) string {
	rs := []rune(s)
	return string(rs) + string(r)
}
