package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// The rules of a package with the model of reflecttree.go: nothing but the tree can have the memory
// of the caller. Each one has a program that breaks that rule only.
func TestReflectTreeRules(t *testing.T) {
	const set = `
		//lean:may_panic
		func Set(spec any) { reflect.ValueOf(spec).Elem().SetString("x") }
`
	tests := []struct{ name, src, want string }{
		{"no other memory", "", ""},
		{"a variable that does not change", `var name = "a"
		func Get() string { return name }`, ""},
		{"a sentinel", `var ErrX = errors.New("x")
		func Get() error { return ErrX }`, ""},
		{"a variable that changes", `var n int
		//lean:requires n < 9
		func Next() int { n++; return n }`, "the package-level variable n, which a function changes"},
		{"an exported variable", `var Name = "a"
		//lean:ensures true
		func Get() string { return Name }`, "the exported variable Name"},
		{"an exported variable that no function uses", `var Name = "a"`, "the exported variable Name"},
		{"a heap type", `
		//lean:heap
		type node struct{ n int; next *node }
		//lean:requires p != nil
		func N(p *node) int { return p.n }`, "the //lean:heap type node"},
		{"a trusted function", `
		//lean:trusted
		func clock() int { return 3 }`, "a //lean:trusted function"},
		{"a concurrent program", `
		func worker() {}
		//lean:system
		func Main() { go worker() }`, "a concurrent program"},
		{"a go statement", `
		//lean:may_panic
		func G(spec any) { go reflect.ValueOf(spec).Elem().SetString("x") }`, "a go statement"},
		{"a second any", `
		//lean:may_panic
		func Two(a, b any) { reflect.ValueOf(a).Elem().SetString("x") }`, "two parameters of type any"},
		{"a pointer", `
		//lean:may_panic
		func Two(a any, p *string) { reflect.ValueOf(a).Elem().SetString("x") }`, "the parameter p of type *string"},
		{"a receiver with a pointer", `
		type T struct{ p *string }
		//lean:may_panic
		func (r T) Two(a any) { reflect.ValueOf(a).Elem().SetString("x") }`, "the parameter r of type T"},
		{"a flat struct", `
		type T struct{ a [2]string; n int }
		//lean:may_panic
		func (r T) Two(a any) { reflect.ValueOf(a).Elem().SetString(r.a[0]) }`, ""},
		{"an argument that is not the value of the caller", `
		//lean:may_panic
		func Three() { Set(3) }`, "an argument of type int for the parameter spec"},
		{"a function literal", `
		//lean:ensures true
		func F(n int) int { f := func(x int) int { return x }; return f(n) }`, "a function literal"},
		{"a defer statement", `
		//lean:may_panic
		func D(spec any) { defer reflect.ValueOf(spec).Elem().SetString("x") }`, "a defer statement"},
		{"a method that is not in the list", `
		//lean:may_panic
		func M(spec any) { reflect.ValueOf(spec).Elem().SetInt(3) }`, "the method SetInt of a reflect.Value"},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			imports := "import \"reflect\"\n"
			if strings.Contains(tc.src, "errors.") {
				imports += "import \"errors\"\n"
			}
			src := "package p\n" + imports + tc.src + "\n" + set
			res, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
			switch {
			case tc.want == "" && err != nil:
				t.Fatal(err)
			case tc.want == "" && !strings.Contains(res.Gen, "reflect : Go2Lean.ReflectTree.St"):
				t.Error("the state has no tree")
			case tc.want != "" && (err == nil || !strings.Contains(err.Error(), tc.want)):
				t.Errorf("want %q, got %v", tc.want, err)
			}
		})
	}
}

// Another package of the program gives a value of its own, and can read it: the model of the callee
// has only the tree. And a function of another package can read a variable that the tree has.
func TestReflectTreeDeps(t *testing.T) {
	for name, want := range map[string]string{
		"use":   "a call from another package, which gives an argument of its own type",
		"calls": "a call of example.com/reflecttreedep/conf.Name",
	} {
		_, err := Dir(filepath.Join("testdata", "reflecttreedep", name), Options{})
		if err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

// A package with no parameter of type any that goes to reflect.ValueOf has the model of reflect.go.
func TestReflectTreeNotNeeded(t *testing.T) {
	src := `package p
import "reflect"
func Set(s *string) { reflect.ValueOf(s).Elem().SetString("x") }`
	_, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
	want := "the model of a reflect.Value supports metadata and copied scalar getters"
	if err == nil || !strings.Contains(err.Error(), want) {
		t.Errorf("want %q, got %v", want, err)
	}
}
