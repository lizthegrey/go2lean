package diff

import (
	"maps"
	"regexp"
	"strings"

	"github.com/kitproj/go2lean/internal/translate"
)

// A stateSet is a set of variables of the package, or all of its state.
type stateSet struct {
	all  bool
	vars map[string]bool
}

func (s *stateSet) add(o stateSet) {
	s.all = s.all || o.all
	if s.vars == nil {
		s.vars = map[string]bool{}
	}
	maps.Copy(s.vars, o.vars)
}

// some tells if the set is not empty.
func (s stateSet) some() bool { return s.all || len(s.vars) > 0 }

// meets tells if the two sets have a variable in common.
func (s stateSet) meets(o stateSet) bool {
	if !s.some() || !o.some() {
		return false
	}
	if s.all || o.all {
		return true
	}
	for v := range s.vars {
		if o.vars[v] {
			return true
		}
	}
	return false
}

// stateUse is the variables that a function reads or writes, and those that it writes.
type stateUse struct{ used, written stateSet }

var memField = regexp.MustCompile(`(?m)^  (\S+) : `)

// stateVars reads the variables that each function of the package uses, with the functions
// that it calls, from the model: (← get).x and { mem with x := v }. A function that uses
// the nodes of a //lean:heap type, or calls a function of another package, can use all of the state.
func stateVars(res *translate.Result, deps []depModel) map[string]stateUse {
	if !res.State {
		return nil
	}
	_, decl, ok := strings.Cut(res.Gen, "\nstructure "+res.MemName+" where\n")
	if ok {
		decl, _, ok = strings.Cut(decl, "\n  deriving")
	}
	var fields []string
	for _, m := range memField.FindAllStringSubmatch(decl, -1) {
		if m[1] != "world" {
			fields = append(fields, m[1])
		}
	}
	bodies := funcBodies(res)
	direct := map[string]stateUse{}
	calls := map[string][]string{}
	for name, b := range bodies {
		var u stateUse
		if !ok || strings.Contains(b, "Heap.") || strings.Contains(b, "Ptr.") {
			u.used.all, u.written.all = true, true
		}
		for _, d := range deps {
			if strings.Contains(b, d.namespace+".") {
				u.used.all, u.written.all = true, true
			}
		}
		for _, f := range fields {
			if strings.Contains(b, f+" := ") {
				u.written.add(stateSet{vars: map[string]bool{f: true}})
			}
			if strings.Contains(b, f) {
				u.used.add(stateSet{vars: map[string]bool{f: true}})
			}
		}
		direct[name] = u
		for _, id := range identRe.FindAllString(b, -1) {
			if id = strings.TrimPrefix(id, res.Namespace+"."); id != name && bodies[id] != "" {
				calls[name] = append(calls[name], id)
			}
		}
	}
	out := map[string]stateUse{}
	for name := range bodies {
		var u stateUse
		seen := map[string]bool{}
		var walk func(string)
		walk = func(f string) {
			if seen[f] {
				return
			}
			seen[f] = true
			u.used.add(direct[f].used)
			u.written.add(direct[f].written)
			for _, g := range calls[f] {
				walk(g)
			}
		}
		walk(name)
		out[name] = u
	}
	return out
}
