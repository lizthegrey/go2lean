// Package switchbreak has cases that end with a break.
package switchbreak

// Only has a break as the only statement of a case.
//
//lean:ensures k == 0 ==> result == 1
//lean:ensures k == 1 ==> result == 5
//lean:ensures k != 0 && k != 1 ==> result == 7
func Only(k int) int {
	n := 1
	switch k {
	case 0:
		break
	case 1:
		n = 5
		break
	default:
		n = 7
	}
	return n
}

// End has breaks at the end of the branches of an if. The code after the
// switch runs in each case.
//
//lean:ensures k == 0 && b ==> result == 12
//lean:ensures k == 0 && !b && c ==> result == 13
//lean:ensures k == 0 && !b && !c ==> result == 14
//lean:ensures k != 0 ==> result == 10
func End(k int, b, c bool) int {
	n := 0
	switch {
	case k == 0:
		if b {
			n = 2
			break
		} else if c {
			n = 3
			break
		} else {
			n = 4
			{
				break
			}
		}
	default:
		break
	}
	return n + 10
}

// Zeros counts the zeros. The break leaves the switch and not the loop.
//
//lean:ensures 0 <= result && result <= len(s)
//lean:ensures len(s) == 2 && s[0] == 1 && s[1] == 0 ==> result == 1
func Zeros(s []int) int {
	n := 0
	//lean:invariant 0 <= n && n <= i && i <= len(s)
	//lean:invariant len(s) == 2 && s[0] == 1 && s[1] == 0 && i <= 1 ==> n == 0
	//lean:invariant len(s) == 2 && s[0] == 1 && s[1] == 0 && i == 2 ==> n == 1
	//lean:decreases len(s) - i
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case 1:
			break
		case 0:
			n++
		}
	}
	return n
}

// Inner has a switch at the end of a case.
func Inner(a, b int) int {
	n := 0
	switch a {
	case 1:
		switch b {
		case 1:
			n = 1
			break
		default:
			n = 2
		}
		n += 10
		break
	case 2:
		n = 3
	}
	return n
}

// First has a loop at the end of a case. The break leaves the loop, so it stays.
func First(k int, s []int) int {
	n := 0
	switch k {
	case 1:
		for _, v := range s {
			n += v
			if v == 1 {
				break
			}
		}
	}
	return n
}

// Tens has a continue at the end of a case. It skips the code after the switch, so it stays.
func Tens(s []int) int {
	n := 0
	for _, v := range s {
		switch v {
		case 0:
			continue
		}
		n += 10
	}
	return n
}

// Kind has a break in a type switch.
func Kind(x any) int {
	n := 0
	switch v := x.(type) {
	case int:
		n = v
		break
	case string:
		break
	default:
		n = -1
	}
	return n
}
