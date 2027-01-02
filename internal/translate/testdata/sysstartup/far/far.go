// Command far imports a package of another module that waits.
package main

import _ "example.com/other"

// main does nothing.
//
//lean:system
func main() {}
