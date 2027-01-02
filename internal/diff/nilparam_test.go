package diff

import (
	"fmt"
	"strings"
)

// nilParamCases are functions that write a pointer parameter, copy it, and set it to
// nil (issue #1624). The caller gets the memory back that the parameter had, so it
// sees a write through the copy after that: in the function, in a function that it
// calls, or in the caller, if the copy is a result. The np_set_ cases set it to another
// value with :=.
func nilParamCases() []aliasCase {
	var out []aliasCase
	copies := []struct{ name, set, place string }{
		{"var", "q := p\n\tp = nil", "q"},
		{"swap", "var q *K\n\tp, q = nil, p", "q"},
		{"define", "p, q := nil, p", "q"},
		{"twice", "r := p\n\tq := r\n\tr = nil\n\tp = nil", "q"},
		{"struct", "b := B{k: p}\n\tp = nil", "b.k"},
		{"slice", "b := []*K{p}\n\tp = nil", "b[0]"},
		{"again", "q := p\n\tp = nil\n\tp = nil", "q"},
		{"loop", "q := p\n\tfor range 2 {\n\t\tp = nil\n\t}", "q"},
	}
	for _, c := range copies {
		for _, use := range []string{"write", "elem", "call", "result", "read"} {
			name := strings.Join([]string{"np", c.name, use}, "_")
			q, res, body, after := c.place, "int", "", "r"
			switch use {
			case "write":
				body = q + ".x = 7\n\treturn 0"
			case "elem":
				body = q + ".s[0] = 7\n\treturn 0"
			case "call":
				body = "put_" + name + "(" + q + ")\n\treturn 0"
			case "result":
				res, body, after = "*K", "return "+q, "r.x"
			case "read":
				body = "return " + q + ".x"
			}
			var b strings.Builder
			fmt.Fprintf(&b, "package aliasgen\n\n")
			if use == "call" {
				fmt.Fprintf(&b, "func put_%s(p *K) { p.x = 7 }\n", name)
			}
			fmt.Fprintf(&b, "func case_%s(p *K) %s {\n\tp.x = 5\n\t%s\n\t%s\n}\n", name, res, c.set, body)
			fmt.Fprintf(&b, "func Case_%s() (int, int, int) {\n\tk := &K{x: 1, s: mk()}\n\tr := case_%s(k)\n", name, name)
			if use == "result" {
				fmt.Fprintf(&b, "\tr.x = 9\n")
			}
			fmt.Fprintf(&b, "\treturn %s, k.x, at(k.s)\n}\n", after)
			out = append(out, aliasCase{name, b.String()})
		}
	}
	// p, n := v, 1 sets a parameter that the function writes, as p = v does: in a
	// tuple definition only n is new. The caller keeps its own value.
	for _, c := range []struct{ name, typ, write, value, again, arg, read string }{
		{"ptr", "*K", "p.x = 5", "&K{}", "p.x = 7", "k", "k.x"},
		{"other", "*K", "p.x = 5", "&K{x: 3}", "p.s = nil", "k", "k.x"},
		{"slice", "[]int", "p[0] = 5", "[]int{1, 2}", "p[0] = 7", "k.s", "k.s[0]"},
		{"map", "map[int]int", "p[0] = 5", "map[int]int{}", "p[0] = 7", "m", "m[0]"},
		{"call", "*K", "p.x = 5", "", "p.x = 7", "k", "k.x"},
	} {
		name := "np_set_" + c.name
		var b strings.Builder
		fmt.Fprintf(&b, "package aliasgen\n\n")
		value := c.value + ", 1"
		if c.value == "" {
			value = "two_" + name + "()"
			fmt.Fprintf(&b, "func two_%s() (*K, int) { return &K{}, 1 }\n", name)
		}
		fmt.Fprintf(&b, "func case_%s(p %s) int {\n\t%s\n\tp, n := %s\n\t%s\n\treturn n\n}\n", name, c.typ, c.write, value, c.again)
		fmt.Fprintf(&b, "func Case_%s() (int, int, int) {\n\tk, m := &K{x: 1, s: mk()}, map[int]int{0: 1}\n\tr := case_%s(%s)\n\treturn r, %s, k.x + m[0]\n}\n", name, name, c.arg, c.read)
		out = append(out, aliasCase{name, b.String()})
	}
	return out
}
