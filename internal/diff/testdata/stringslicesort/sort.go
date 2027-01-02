package stringslicesort

import "sort"

//lean:ensures true
func Ordered(a, b string) (string, string, string, string) {
	x := make(sort.StringSlice, 4)
	x[0] = a
	x[1] = "\xff"
	x[2] = b
	x[3] = a
	x.Sort()
	return x[0], x[1], x[2], x[3]
}

//lean:ensures true
func Empty() int {
	x := make(sort.StringSlice, 0)
	x.Sort()
	return len(x)
}

//lean:ensures true
func Join(a []string) string {
	x := make(sort.StringSlice, len(a))
	for i, v := range a {
		x[i] = v
	}
	x.Sort()
	out := ""
	for _, v := range x {
		out += v
	}
	return out
}

// A rewritten local alias must read the sorted element at the same index.
//
//lean:ensures true
func First(a, b string) string {
	x := make(sort.StringSlice, 2)
	x[0] = a
	x[1] = b
	p := &x[0]
	x.Sort()
	return *p
}
