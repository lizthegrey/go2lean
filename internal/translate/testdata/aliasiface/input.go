package aliasiface

type P struct {
	n    int
	next *P
}

// Ptr: q has the type of p.next, so it is nil when p.next is.
func Ptr(p *P) bool {
	p.n = 1
	q := p.next
	return q != nil
}
