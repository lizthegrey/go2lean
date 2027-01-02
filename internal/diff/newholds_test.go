package diff

import (
	"fmt"
	"strings"
)

// The memory that a new local holds (issue #1572): a function puts a slice or a
// map of its parameter in a new value, takes it out of the parameter, and
// writes it through the new value. The caller has an old name for the memory,
// or not. After the statement that takes it out, only the caller can see that
// the write reaches its memory.

// holdForm is a way to hold the value of type typ at the place src: the
// statements that make the holder, and the place of the value in it.
type holdForm struct {
	name string
	make func(name, typ, src string) (extra, pre, place string)
}

var holdForms = []holdForm{
	{"ptr", func(name, typ, src string) (string, string, string) {
		return fmt.Sprintf("type W_%s struct{ f %s }\n", name, typ), fmt.Sprintf("w := &W_%s{f: %s}", name, src), "w.f"
	}},
	{"lit", func(name, typ, src string) (string, string, string) {
		return "", fmt.Sprintf("w := []%s{%s}", typ, src), "w[0]"
	}},
	{"map", func(name, typ, src string) (string, string, string) {
		return "", fmt.Sprintf("w := map[int]%s{0: %s}", typ, src), "w[0]"
	}},
	{"conv", func(name, typ, src string) (string, string, string) {
		return fmt.Sprintf("type C_%s %s\n", name, typ), fmt.Sprintf("w := C_%s(%s)", name, src), "w"
	}},
	{"copy", func(name, typ, src string) (string, string, string) {
		return "", fmt.Sprintf("w := make([]%s, 1)\n\tcopy(w, []%s{%s})", typ, typ, src), "w[0]"
	}},
	{"nested", func(name, typ, src string) (string, string, string) {
		return fmt.Sprintf("type W_%s struct{ f %s }\n", name, typ),
			fmt.Sprintf("v := &W_%s{f: %s}\n\tw := []*W_%s{v}", name, src, name), "w[0].f"
	}},
}

// holdCuts are the statements that take the value out of the parameter, with
// the new value of its kind.
var holdCuts = []string{"nil", "new", "none"}

func holdCases() []aliasCase {
	var out []aliasCase
	for _, k := range aliasKinds {
		if k.name != "sl" && k.name != "mp" {
			continue
		}
		src := "t." + k.name
		for _, h := range holdForms {
			for _, cut := range holdCuts {
				for _, old := range []string{"old", "alone"} {
					for _, use := range []string{"write", "call"} {
						name := strings.Join([]string{"hd", h.name, k.name, cut, old, use}, "_")
						extra, pre, place := h.make(name, k.typ, src)
						var b strings.Builder
						fmt.Fprintf(&b, "package aliasgen\n\n%s", extra)
						if use == "call" {
							fmt.Fprintf(&b, "func put_%s(p %s) { %s }\n", name, k.typ, k.write("p", "7"))
						}
						fmt.Fprintf(&b, "func case_%s(t *T) {\n\t%s\n", name, pre)
						switch cut {
						case "nil":
							fmt.Fprintf(&b, "\t%s = nil\n", src)
						case "new":
							fmt.Fprintf(&b, "\t%s = %s\n", src, k.val)
						}
						if use == "call" {
							fmt.Fprintf(&b, "\tput_%s(%s)\n}\n", name, place)
						} else {
							fmt.Fprintf(&b, "\t%s\n}\n", k.write(place, "7"))
						}
						fmt.Fprintf(&b, "func Case_%s() (int, int) {\n\tt := newT()\n", name)
						if old == "old" {
							fmt.Fprintf(&b, "\to := %s\n\tcase_%s(t)\n\treturn digest(t), %s\n}\n", src, name, k.read("o"))
						} else {
							fmt.Fprintf(&b, "\tcase_%s(t)\n\treturn digest(t), 0\n}\n", name)
						}
						out = append(out, aliasCase{name, b.String()})
					}
				}
			}
		}
	}
	return out
}
