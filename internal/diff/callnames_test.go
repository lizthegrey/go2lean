package diff

import (
	"fmt"
	"strings"
)

// callNamesCases are calls that get two names for one memory (issue #1581): two
// results of a call or two fields of a struct. The call writes through the
// first name, a field or memory behind it, and reads through the second one, or
// through no name. In the cases of "other" the names are for different memory.
func callNamesCases() []aliasCase {
	var out []aliasCase
	writes := []struct{ name, w, r string }{
		{"field", "p.x = 7", "q.x"},
		{"inc", "p.x++", "q.x"},
		{"elem", "p.s[0] = 7", "at(q.s)"},
		{"whole", "*p = K{x: 7, s: mk()}", "q.x + at(q.s)"},
	}
	for _, from := range []string{"results", "fields"} {
		for _, mem := range []string{"same", "other"} {
			for _, w := range writes {
				for _, use := range []string{"read", "none"} {
					name := strings.Join([]string{"cn", from, mem, w.name, use}, "_")
					second := "k"
					if mem == "other" {
						second = "&K{x: 2, s: mk()}"
					}
					ret := w.r
					if use == "none" {
						ret = "3"
					}
					var b strings.Builder
					fmt.Fprintf(&b, "package aliasgen\n\n")
					make, args := "a, b := two_"+name+"()", "a, b"
					if from == "results" {
						fmt.Fprintf(&b, "func two_%s() (*K, *K) {\n\tk := &K{x: 1, s: mk()}\n\treturn k, %s\n}\n", name, second)
					} else {
						fmt.Fprintf(&b, "type P_%s struct{ a, b *K }\n\nfunc two_%s() P_%s {\n\tk := &K{x: 1, s: mk()}\n\treturn P_%s{k, %s}\n}\n", name, name, name, name, second)
						make, args = "a := two_"+name+"()", "a.a, a.b"
					}
					fmt.Fprintf(&b, "func wr_%s(p, q *K) int {\n\t%s\n\treturn %s\n}\n", name, w.w, ret)
					fmt.Fprintf(&b, "func Case_%s() int {\n\t%s\n\tr := wr_%s(%s)\n\treturn r\n}\n", name, make, name, args)
					out = append(out, aliasCase{name, b.String()})
				}
			}
		}
	}
	return out
}
