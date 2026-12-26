// Package targetorderreject has an index in a target that reads what the call on the
// right side writes, in a form that the Go compiler can evaluate before the call or
// after it (issue #1204).
package targetorderreject

type pt struct{ a, b int }

type S struct {
	s string
	w []int
}

//lean:ensures true
func set(w []int) int {
	if len(w) > 0 {
		w[0] = 2
	}
	return 5
}

//lean:ensures true
func (s *S) next() int {
	s.s = "bb"
	return 5
}

//lean:requires 0 < len(w) && m != nil
//lean:ensures true
func Struct(m map[pt]int, w []int) { m[pt{w[0], 0}] = set(w) }

//lean:requires 0 < len(w) && m != nil
//lean:ensures true
func Bool(m map[bool]int, w []int) { m[w[0] < 2] = set(w) }

//lean:requires 0 < len(w) && m != nil
//lean:ensures true
func Small(m map[uint8]int, w []int) { m[uint8(w[0])] = set(w) }

//lean:requires s != nil && 0 < len(s.s) && m != nil
//lean:ensures true
func (s *S) Part(m map[string]int) { m[s.s[:1]] = s.next() }

//lean:requires s != nil && 0 < len(s.s) && m != nil
//lean:ensures true
func (s *S) Convert(m map[int]int) { m[int([]byte(s.s)[0])] = s.next() }

//lean:requires s != nil && m != nil
//lean:ensures true
func (s *S) Join(m map[string]int) { m[s.s+"x"] = s.next() }
