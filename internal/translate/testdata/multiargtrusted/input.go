// Package multiargtrusted is multiarg for a //lean:trusted function, in a package
// with contracts.
package multiargtrusted

func two() (int, int) { return 1, 2 }

//lean:trusted
func swap(a, b int) (int, int) { return b, a }

//lean:ensures true
func Return() (int, int) { return swap(two()) }

//lean:ensures true
func Define() int {
	x, _ := swap(two())
	return x
}
