// Package sysstat asks the disk about a file in a concurrent program.
package sysstat

import "os"

//lean:system
func Look() {
	path := "x"
	if info, err := os.Stat(path); err == nil && info.IsDir() {
		panic("a directory")
	}
	ok := map[string]bool{}
	_, err := os.Lstat("y")
	ok["y"] = err == nil
}
