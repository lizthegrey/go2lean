// Package leanwords has loops with variables whose names mean something in Lean
// or in the model.
package leanwords

// Count has a variable done, which is not the done of the model's invariants.
//
//lean:requires n >= 0
//lean:ensures result == n
func Count(n int) int {
	done := 0
	//lean:invariant 0 <= done && done <= n
	//lean:decreases n - done
	for done < n {
		done++
	}
	return done
}

// From has a variable from, a word of Lean, in entry(x).
//
//lean:requires n >= 0
//lean:ensures result == n
func From(n int) int {
	from := 0
	//lean:invariant entry(from) == 0 && 0 <= from && from <= n
	//lean:decreases n - from
	for from < n {
		from++
	}
	return from
}
