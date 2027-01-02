// Package stateclock stores the clock in a variable of the package, and has other
// variables that no unknown value reaches (issue #866).
package stateclock

import (
	"math"
	"time"
)

var (
	at    int64
	copyA int64
	count int
	last  float64
)

func Now() { at = time.Now().Unix() }

func At() int64 { return at }

// Copy writes what it reads: Copied has the clock too.
func Copy() { copyA = at }

func Copied() int64 { return copyA }

func Erf(n int) { last = math.Erf(float64(n%7) / 3) }

func Inc() { count++ }

// Less reads count only: a wrong < is a difference also after a call of Erf or Now.
func Less(n int) int {
	m := n
	if count >= 1 && m < n {
		return 1
	}
	return 0
}
