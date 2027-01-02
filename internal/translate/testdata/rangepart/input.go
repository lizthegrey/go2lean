// Package rangepart ranges over a part of a slice in a function that writes a slice
// (#1566).
package rangepart

type N struct{ k int }

type T struct {
	xs []int
	ps []*N
}

// Rest appends to another slice.
func Rest(s []int) []int {
	var out []int
	for _, x := range s[1:] {
		out = append(out, x)
	}
	return out
}

// Fill writes another slice at the index of the pass.
func Fill(t *T, dst []int, i, j int) {
	for k, x := range t.xs[i:j] {
		if k < len(dst) {
			dst[k] = x
		}
	}
}

// Sum reads through the pointers in the part.
func Sum(t *T) int {
	b := make([]int, 3)
	for i, p := range t.ps[1:] {
		if p != nil {
			b[i%3] += p.k
		}
	}
	return b[0] + b[1]*3 + b[2]*5
}

// Join is a list with a separator.
func Join(s []string) []byte {
	var b []byte
	if len(s) == 0 {
		return b
	}
	b = append(b, s[0]...)
	for _, x := range s[1:] {
		b = append(b, ',')
		b = append(b, x...)
	}
	return b
}

// Index has only the index, so the body can write the elements.
func Index(s []int) {
	for i := range s[1:] {
		s[i] += s[i+1]
	}
}
