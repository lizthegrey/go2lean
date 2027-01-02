// Command deep imports a package that waits, through another one.
package main

import _ "example.com/sysstartup/mid"

// main does nothing.
//
//lean:system
func main() {}
