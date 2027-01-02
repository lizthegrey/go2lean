// Package conf has an exported variable.
package conf

var Text = "a"

//lean:ensures result == "a"
func Name() string { return Text }
