// Package storenewreject has functions that store a pointer parameter in a struct, and
// where go2lean does not know that the two copies of the model are the same (#1566).
package storenewreject

type K struct {
	x int
	s []int
}

type In struct{ h *K }

type V struct {
	f, g *K
	in   In
	n    int
}

// After writes the parameter after the store.
func After(p *K) *V {
	v := new(V)
	v.f = p
	p.x = 1
	return v
}

// Old has a struct that the caller has too.
func Old(v *V, x K, p *K) {
	v.f = p
	*v.f = x
}

// Copy has a second name for the struct of the caller.
func Copy(q *V, x K, p *K) *V {
	v := q
	v.f = p
	*v.f = x
	return v
}

// Between has a statement between the store and the write.
func Between(x K, p *K) *V {
	v := new(V)
	v.f = p
	v.n = 1
	*v.f = x
	return v
}

// Other writes through another field.
func Other(x K, p, q *K) *V {
	v := &V{g: q}
	v.f = p
	*v.g = x
	return v
}

// Self reads the memory that it writes through the new struct.
func Self(p *K) *V {
	v := new(V)
	v.f = p
	*v.f = *p
	return v
}

// Deep has a field of a field.
func Deep(x K, p *K) *V {
	v := new(V)
	v.in.h = p
	*v.in.h = x
	return v
}

// Two stores the parameter two times.
func Two(x K, p *K) *V {
	v := new(V)
	v.g = p
	v.f = p
	*v.f = x
	return v
}

func new2(x K, p *K) *V {
	v := new(V)
	v.f = p
	*v.f = x
	return v
}

// ByResult writes through the result, and reads the parameter.
func ByResult(x K, p *K) int {
	v := new2(x, p)
	v.f.x = 9
	return p.x
}

// ByParam writes the parameter, and reads the result.
func ByParam(x K, p *K) int {
	v := new2(x, p)
	p.x = 9
	return v.f.x
}

// ByValue writes the memory of the value that was stored.
func ByValue(x K, p *K) int {
	v := new2(x, p)
	x.s[0] = 9
	return v.f.s[0]
}
