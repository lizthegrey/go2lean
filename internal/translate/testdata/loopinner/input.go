// Package loopinner has loops with an inner loop that moves the same index, and no
// //lean:decreases line: go2lean supplies the measure, and what the inner loop does (issue #1843).
package loopinner

//lean:requires len(json) < 1000000
//lean:ensures true
func Strings(json string) int {
	n := 0
	//lean:invariant 0 <= i
	for i := 0; i < len(json); i++ {
		if json[i] == '"' {
			i++
			//lean:invariant 0 <= i
			for ; i < len(json); i++ {
				if json[i] == '"' {
					break
				}
			}
			n++
		}
	}
	return n
}

//lean:requires len(json) < 1000000
//lean:ensures true
func Escapes(json string) int {
	n := 0
	//lean:invariant 0 <= i
	for i := 0; i < len(json); i++ {
		if json[i] == '"' {
			i++
			//lean:invariant 0 <= i
			for ; i < len(json); i++ {
				if json[i] == '"' {
					break
				}
				if json[i] == '\\' {
					i++
				}
			}
			n++
		}
	}
	return n
}

//lean:requires len(b) < 1000000
//lean:ensures true
func Runs(b []byte) int {
	n := 0
	//lean:invariant 0 <= i
	for i := 0; i < len(b); {
		c := b[i]
		i++
		//lean:invariant 0 <= i
		for i < len(b) && b[i] == c {
			i++
		}
		n++
	}
	return n
}

//lean:requires len(b) < 1000000
//lean:ensures true
func Down(b []byte) int {
	n := 0
	//lean:invariant i < len(b)
	for i := len(b) - 1; i >= 0; i-- {
		//lean:invariant i < len(b)
		for i >= 0 && b[i] == ' ' {
			i--
		}
		n++
	}
	return n
}

//lean:ensures true
func Small(m uint8) int {
	n := 0
	for i := uint8(0); i < 200; i++ {
		for i < m && i < 100 {
			i += 3
		}
		n++
	}
	return n
}

//lean:requires len(b) < 1000000
//lean:ensures true
func Net(b []byte) int {
	n := 0
	//lean:invariant 0 <= i
	for i := 0; i < len(b); i++ {
		if b[i] == '\\' {
			i += 5
			n++
			i--
		}
	}
	return n
}

//lean:ensures true
func Leaves(b []byte, k int) int {
	i := 0
	//lean:invariant 0 <= i
	for i < len(b) {
		if b[i] == 'x' {
			i = k
			return i
		}
		if b[i] == 'y' {
			i = len(b)
			break
		}
		i++
	}
	return i
}

//lean:requires len(b) < 1000000
//lean:ensures true
func TwoBounds(b []byte, m int) int {
	n := 0
	//lean:invariant 0 <= i
	for i := 0; i < len(b); i++ {
		//lean:invariant 0 <= i
		for i < m && i < len(b) && b[i] == ' ' {
			i++
		}
		n++
	}
	return n
}
