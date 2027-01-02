// Package uselimits has contracts that depend on the values of the variables of package
// limits: go_verify unfolds the ones of a basic type, and the small structs.
package uselimits

import "example.com/multipkg/limits"

//lean:ensures result == 21
func Sum() int { return limits.Limit + limits.Next }

//lean:ensures result == (n < 10)
func Small(n int) bool { return n < limits.Limit }

//lean:ensures result == "abc"
func Name() string { return limits.Name }

//lean:ensures result
func Flag() bool { return limits.Flag }

//lean:ensures result == 2
func Y() int { return limits.Origin.Y }

//lean:ensures result == 2*limits.Limit
func Loop() int {
	s := 0
	//lean:invariant s == 2*i && 0 <= i && i <= limits.Limit
	//lean:decreases limits.Limit - i
	for i := 0; i < limits.Limit; i++ {
		s += 2
	}
	return s
}

//lean:ensures result == 0
func Zero() int { return limits.Zero }

//lean:ensures true
func At(i int) byte {
	if 0 <= i && i < len(limits.Text) {
		return limits.Text[i]
	}
	return 0
}

//lean:ensures true
func AtField(i int) byte {
	if 0 <= i && i < len(limits.Long.S) {
		return limits.Long.S[i]
	}
	return 0
}
