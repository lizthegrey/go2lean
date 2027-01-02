package syssharedentryreject

type graph struct{ Parents map[string][]string }

func replace(g *graph) { g.Parents["t"] = []string{"x"} }

//lean:system
func Replacement() {
	d := &graph{Parents: map[string][]string{"t": {"a", "b"}}}
	alias := d
	for _, v := range d.Parents["t"] {
		replace(alias)
		_ = v
	}
}

//lean:system
func Delete() {
	d := &graph{Parents: map[string][]string{"t": {"a", "b"}}}
	for _, v := range d.Parents["t"] {
		go func(g *graph) { delete(g.Parents, "t") }(d)
		_ = v
	}
}

//lean:system
func Rebind() {
	d := &graph{Parents: map[string][]string{"t": {"a", "b"}}}
	alias := d
	for _, v := range d.Parents["t"] {
		alias.Parents = nil
		_ = v
	}
}

type node struct{ Name string }

//lean:system
func FieldReplacement() {
	d := &graph{Parents: map[string][]string{"t": {"a", "b"}}}
	n := &node{Name: "t"}
	alias := d
	for range d.Parents[n.Name] {
		replace(alias)
	}
}

//lean:system
func IndirectKey() {
	d := &graph{Parents: map[string][]string{}}
	nodes := map[string]*node{}
	for range d.Parents[nodes["x"].Name] {
	}
}
