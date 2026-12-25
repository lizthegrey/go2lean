// Package switchbreakreject has breaks that skip code of the case.
package switchbreakreject

func Middle(k int, b bool) int {
	n := 1
	switch k {
	case 0:
		if b {
			break
		}
		n = 2
	}
	return n
}

// Loop has a break before a statement that is not the last of its block.
func Loop(s []int) int {
	n := 0
	for _, v := range s {
		switch {
		case v == 0:
			{
				if n > 3 {
					break
				}
			}
			n++
		}
	}
	return n
}
