// Command convparam converts a short slice to an array through a type parameter.
package main

func conv[T ~[4]int](s []int, _ T) T { return T(s) }

var a = conv(nil, [4]int{})

// main does nothing.
//
//lean:system
func main() {}
