package diff

import (
	"fmt"
	"strings"
)

// storeNewCases are functions that write a pointer parameter and store it in a new
// struct that they give back (#1566). The caller has two names for the memory then: its
// argument, and the field of the result. So go2lean may only accept a case that does
// not write one of the two while the other is read.
func storeNewCases() []aliasCase {
	var out []aliasCase
	type part struct{ name, code string }
	decls := []part{{"new", "v := new(B)"}, {"lit", "v := &B{}"}, {"old", "v := q"}}
	cores := []part{
		{"through", "v.k = p\n\t*v.k = y"},
		{"before", "*p = y\n\tv.k = p"},
		{"after", "v.k = p\n\tp.x = 4"},
		{"self", "v.k = p\n\t*v.k = *p"},
	}
	posts := []part{{"none", ""}, {"param", "p.x = 7"}, {"field", "v.k.x = 7"}, {"other", "v.k = &K{x: 3, s: mk()}\n\tv.k.x++"}, {"nil", "p = nil"}}
	uses := []part{{"read", ""}, {"res", "r.k.x = 9"}, {"arg", "k.x = 9"}, {"elem", "r.k.s[0] = 9"}, {"val", "y.s[0] = 9"}}
	for _, d := range decls {
		for _, c := range cores {
			for _, p := range posts {
				for _, u := range uses {
					name := strings.Join([]string{"sn", d.name, c.name, p.name, u.name}, "_")
					out = append(out, aliasCase{name, fmt.Sprintf(`package aliasgen

func case_%[1]s(p *K, y K, q *B) *B {
	%[2]s
	%[3]s
	%[4]s
	return v
}

func Case_%[1]s() (int, int, int) {
	k, y := &K{x: 1, s: mk()}, K{x: 2, s: mk()}
	r := case_%[1]s(k, y, &B{})
	%[5]s
	return r.k.x*100 + at(r.k.s), k.x*100 + at(k.s), at(y.s)
}
`, name, d.code, c.code, p.code, u.code)})
				}
			}
		}
	}
	return out
}
