// Package anykeys has maps with an any key (issue #340). The proofs need no work by hand
// if each key is a number, a string or another plain value.
package anykeys

// Put sets a key and reads it.
//
//lean:ensures result == 7
func Put(s string) int {
	m := map[any]int{}
	m[s] = 7
	return m[s]
}

// Types has two keys: Go compares the types too.
//
//lean:ensures result == 12
func Types(n int) int {
	m := map[any]int{}
	m[n] = 1
	m[int64(n)] = 2
	return 10*m[n] + m[int64(n)]
}

// Literal reads a literal, also with a key that it does not have.
//
//lean:ensures result == 5
func Literal(a int) int {
	m := map[any]int{a: 2, "x": 3}
	return m[a] + m["x"] + m[nil]
}

// Delete removes the only key.
//
//lean:ensures result == 0
func Delete(n int) int {
	m := map[any]int{n: 1}
	delete(m, n)
	return m[n]
}

// Get reads a map of the caller. The contract must say that the model knows the map and
// the key.
//
//lean:requires known(m, k)
//lean:ensures result == value(m, k)
func Get(m map[any]int, k any) int { return m[k] }

// Port reads a fixed key of a map of the caller.
//
//lean:requires known(m, "port")
//lean:ensures result == value(m, "port")
func Port(m map[any]int) int { return m["port"] }

//lean:def m ≠ .other ∧ k.plain = true
func known(m map[any]int, k any) bool { return false }

//lean:def ((m.look k).getD default).toInt
func value(m map[any]int, k any) int { return 0 }

// Use calls Get.
//
//lean:ensures result == 1
func Use(s string) int {
	m := map[any]int{s: 1}
	return Get(m, s)
}
