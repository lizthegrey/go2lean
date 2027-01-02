package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestAnyMapReject checks the uses of a map[any]V that have no model, and the places where
// the model could lose the stop at a key that is not plain (issue #340).
func TestAnyMapReject(t *testing.T) {
	const length = "\nfunc Len(m map[any]int) int { return len(m) }\n"
	for name, c := range map[string]struct{ src, want string }{
		"first value":     {"import \"errors\"\nvar E = errors.New(\"x\")\nvar M = map[any]int{E: 1}", "the first value of M reaches an operation on a map with an any key"},
		"init":            {"var M = map[any]int{}\nfunc init() { M[1] = 2 }", "an init function reaches an operation on a map with an any key"},
		"init call":       {"var N int\nfunc init() { N = Len(nil) }" + length, "an init function reaches an operation on a map with an any key"},
		"clear":           {"func F(m map[any]int) { clear(m) }", "clear of a value that is not a slice"},
		"clone":           {"import \"maps\"\nfunc F(m map[any]int) map[any]int { return maps.Clone(m) }", "maps.Clone on elements that have"},
		"equal":           {"import \"maps\"\nfunc F(a, b map[any]int) bool { return maps.Equal(a, b) }", "maps.Equal on elements that have"},
		"print":           {"import \"fmt\"\nfunc F(m map[any]int) string { return fmt.Sprint(m) }", "an argument of fmt.Sprint of type map[any]int"},
		"json":            {"import \"encoding/json\"\nfunc F(m map[any]int) string { b, _ := json.Marshal(m); return string(b) }", "json.Marshal requires"},
		"entry":           {"func F(m map[any][]int) { m[1][0] = 2 }", "a write in an entry of a map with an any key"},
		"delete in entry": {"func F(m map[string]map[any]int) { delete(m[\"a\"], 1) }", "delete in an entry of a map of a map with an any key"},
		"array values":    {"func F(m map[any][2]int) int { return m[1][0] }", "a read with values of this type of a map with an any key"},
		"error key":       {"func F(m map[error]int) int { return len(m) }", "a map with an interface key"},
		"struct key":      {"type K struct{ X any }\nfunc F(m map[K]int) int { return len(m) }", "a map with an interface key"},
		"type argument":   {"func G[K comparable](m map[K]int, k K) int { return m[k] }\nfunc F(m map[any]int) int { return G(m, any(1)) }", "the type argument any of the comparable type parameter K"},
		"literal":         {"//lean:may_panic\n//lean:ensures result == 1\nfunc F(m map[any]int) int { f := func() int { return len(m) }; _ = f(); return 1 }", "can stop with an outcome that no contract permits"},
		"function value":  {"func A(f func(map[any]int) int, m map[any]int) int { return f(m) }\n//lean:may_panic\n//lean:ensures result == 1\nfunc F(m map[any]int) int { _ = A(Len, m); return 1 }" + length, "or it uses a map[any]V (issue #340)"},
		"range write":     {"func F(m map[any]int) {\n\tfor k := range m {\n\t\tm[k] = 1\n\t}\n}", "a write in the body of a range loop"},
		"len contract":    {"//lean:ensures result == len(m)\nfunc F(m map[any]int) int { return len(m) }", "a contract cannot read a map with an any key"},
		"nil contract":    {"//lean:requires m != nil\nfunc F(m map[any]int) int { return 1 }", "a contract cannot read a map with an any key"},
		"has contract":    {"//lean:requires has(m, 1)\nfunc F(m map[any]int) int { return 1 }", "a contract cannot read a map with an any key"},
		"read contract":   {"//lean:ensures result == m[1]\nfunc F(m map[any]int) int { return m[1] }", "a contract cannot read a map with an any key"},
	} {
		t.Run(name, func(t *testing.T) {
			_, err := Sources(map[string][]byte{"input.go": []byte("package p\n\n" + c.src + "\n")}, Options{})
			if err == nil || !strings.Contains(err.Error(), c.want) {
				t.Errorf("error = %v, want one with %q", err, c.want)
			}
		})
	}
}

// TestAnyMapMayPanic checks that no contract permits the stop at a key that is not plain,
// also in a function that calls one with an operation on a map[any]V.
func TestAnyMapMayPanic(t *testing.T) {
	res, err := Sources(map[string][]byte{"input.go": []byte(`package p

//lean:may_panic
//lean:ensures result == 1
func Put(m map[any]int, k any) int { m[k] = 1; return 1 }

//lean:may_panic
//lean:ensures result == 1
func Call(k any) int { m := map[any]int{}; return Put(m, k) }

//lean:may_panic
//lean:ensures result == 1
func Range(m map[any]int) int {
	for range m {
	}
	return 1
}

//lean:may_panic
//lean:ensures result == 1
func Nil(m map[any]int) int { _ = m == nil; return 1 }

//lean:may_panic
//lean:ensures result == 1
func None(n int) int { return 1 }
`)}, Options{})
	if err != nil {
		t.Fatal(err)
	}
	if n := strings.Count(res.Gen, "; GoError.mayPanic ⦄"); n != 4 {
		t.Errorf("%d contracts with GoError.mayPanic, want 4:\n%s", n, res.Gen)
	}
}

// TestAnyMapInitAcrossPackages checks that an init function cannot reach an operation on a
// map[any]V in another package either.
func TestAnyMapInitAcrossPackages(t *testing.T) {
	_, err := Dir(filepath.Join("testdata", "anymapinit", "app"), Options{})
	const want = "an init function reaches an operation on a map with an any key"
	if err == nil || !strings.Contains(err.Error(), want) {
		t.Errorf("error = %v, want one with %q", err, want)
	}
}
