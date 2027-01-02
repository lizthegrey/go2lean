// Package storenew has functions that store a pointer parameter in a new struct and
// write through it (#1566).
package storenew

type Value struct {
	value   *[]int
	changed bool
}

// New writes through the field of the new struct, as the constructors of pflag do.
func New(val []int, p *[]int) *Value {
	v := new(Value)
	v.value = p
	*v.value = val
	return v
}

type Int struct{ p *int }

// Lit has a literal.
//
//lean:requires p != nil
//lean:ensures *p == x && result != nil && *result.p == x
func Lit(x int, p *int) *Int {
	v := &Int{}
	v.p = p
	*v.p = x
	return v
}

// Before writes the parameter first.
func Before(x int, p *int) *Int {
	*p = x
	v := new(Int)
	v.p = p
	return v
}

// Reads calls New, and reads both names.
func Reads(a []int, p *[]int) int {
	v := New(a, p)
	return len(*v.value) + len(*p) + len(a)
}
