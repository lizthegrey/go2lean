// Package quantifiername has quantifiers with a variable that has the name that
// the model gives to another variable (issue #1264): the parameter k is k_1 in
// Lean, because a function has the name k.
package quantifiername

func k() {}

// The contracts of these functions are false, and must have no proof.

//lean:requires k == 6
//lean:ensures forall k_1 int :: 0 <= k_1 && k_1 < 3 ==> k_1 == int(k)
func Forall(k uint32) int { return 0 }

//lean:requires k == 6
//lean:ensures exists j, k_1 int :: 0 <= j && j < 3 && 0 <= k_1 && k_1 < 3 && k_1 == int(k)+j
func Exists(k uint32) int { return 0 }

//lean:requires k == 6
//lean:ensures forall k_1 int :: 0 <= k_1 && k_1 < 3 ==> (exists k_1_1 int :: 0 <= k_1_1 && k_1_1 < 3 && k_1_1 == int(k)+k_1)
func Nested(k uint32) int { return 0 }

//lean:requires k == 6
func Loop(k int) int {
	n := 0
	//lean:invariant forall k_1 int :: 0 <= k_1 && k_1 < 3 ==> k_1 == k
	for i := range 3 {
		n += i
	}
	return n
}

// These are true.

//lean:requires k == 6
//lean:ensures forall k_1 int :: 0 <= k_1 && k_1 < 3 ==> k_1 != int(k)
func Differ(k uint32) int { return 0 }

// A field has no other name, and a variable can hide one of the same name.
//
//lean:ensures forall size int :: 0 <= size && size < len(xs) ==> size < len(xs)
//lean:ensures forall i int :: 0 <= i && i < 3 ==> (exists i int :: i == 7) && i < 3
func Hide(xs []int, i int) int { return 0 }
