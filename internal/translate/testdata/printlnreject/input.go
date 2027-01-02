// Package printlnreject has arguments of println that the model does not have.
package printlnreject

// Slice prints an address.
func Slice(s []int) { println(s) }

// Pointer prints an address.
func Pointer(p *int) { println(p) }

// Error prints the words of an interface.
func Error(err error) { println("error:", err) }

// Nil prints nil.
func Nil() { println(nil == error(nil)); print(any(1)) }

// Defer runs println later.
func Defer(n int) int {
	defer println(n)
	return n
}
