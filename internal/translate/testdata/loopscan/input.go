// Package loopscan has loops that scan a slice or a string, and no //lean:decreases line: go2lean
// supplies the measure (issue #1843). Some have a constant index in the condition (issue #1901).
package loopscan

import "bytes"

//lean:ensures true
func Digits(b []byte) int {
	i := 0
	//lean:invariant 0 <= i
	for i < len(b) {
		if b[i] >= '0' && b[i] <= '9' {
			i++
			continue
		}
		if b[i] == '_' {
			i += 1
			continue
		}
		break
	}
	return i
}

//lean:requires len(b) < 1000
//lean:ensures true
func Switch(b []byte) int {
	n := 0
	//lean:invariant 0 <= i
	for i := 0; i < len(b); {
		switch {
		case b[i] == '"':
			n++
			i++
		case b[i] == 'x':
			i += 2
		default:
			i++
		}
	}
	return n
}

//lean:ensures true
func Skip(b []byte) []byte {
	for len(b) > 0 && (b[0] == ' ' || b[0] == '\t') {
		b = b[1:]
	}
	return b
}

//lean:ensures true
func SkipStr(s string) int {
	n := 0
	for len(s) > 0 {
		s = s[1:]
		n++
	}
	return n
}

//lean:ensures true
func NotEmpty(s string) int {
	n := 0
	for s != "" {
		s = s[1:]
		n++
	}
	return n
}

//lean:ensures true
func Trunc(s []int) int {
	n := 0
	for len(s) > 0 {
		n += s[len(s)-1]
		s = s[:len(s)-1]
	}
	return n
}

//lean:ensures true
func Four(s []int) int {
	n := 0
	for len(s) >= 4 {
		n += s[3]
		s = s[4:]
	}
	return n
}

//lean:ensures true
func Paths(b []byte) int {
	n := 0
	for len(b) > 0 {
		if b[0] == 'a' {
			b = b[1:]
			continue
		}
		if len(b) < 2 {
			return n
		}
		b = b[2:]
		n++
	}
	return n
}

//lean:ensures true
func Lines(b []byte) int {
	n := 0
	for {
		i := bytes.IndexByte(b, '\n')
		if i < 0 {
			break
		}
		n++
		b = b[i+1:]
	}
	return n
}

//lean:requires len(s) < 1000
//lean:ensures true
func PostAndBody(s string) int {
	n := 0
	//lean:invariant 0 <= i
	for i := 0; i < len(s); i++ {
		if s[i] == '\\' {
			i++
		}
		n++
	}
	return n
}

//lean:ensures true
func Back(m int) int {
	n := 0
	for i := m; i > 0; {
		if n > 3 {
			i -= 2
		} else {
			i--
		}
		n++
	}
	return n
}

//lean:ensures true
func SwitchBreak(b []byte) int {
	n := 0
	for len(b) > 0 {
		switch b[0] {
		case 'a':
			b = b[1:]
			n++
			break
		case 'b':
			return n
		default:
			b = b[1:]
		}
	}
	return n
}

//lean:ensures true
func Outer(b []byte) int {
	n := 0
loop:
	for len(b) > 0 {
		switch b[0] {
		case 'a':
			b = b[1:]
			continue loop
		case 'b':
			break loop
		}
		n++
		b = b[1:]
	}
	return n
}
