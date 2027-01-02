// Package scan uses Scan, which gives no error and compares with io.EOF.
package scan

import (
	"bufio"
	"strings"
)

//lean:ensures true
func Scans(s string) bool {
	sc := bufio.NewScanner(strings.NewReader(s))
	return sc.Scan()
}
