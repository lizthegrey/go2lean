package translate

import (
	"strings"
	"testing"
)

func TestEnvironmentBackEdge(t *testing.T) {
	for _, tc := range []struct {
		name, body string
		reject     bool
	}{
		{"issue1580", `same := true
a := env.Getenv("A")
//lean:invariant same
for range 2 {
	b := env.Getenv("A")
	if a != b { same = false }
	env.Setenv("A", "x")
}
return same`, true},
		{"nested", `for range 2 { for range 1 { _, _ = env.LookupEnv("A") }; (env.Unsetenv)("A") }; return true`, true},
		{"condition", `for env.Getenv("A") == "" { env.Setenv("A", "x") }; return true`, true},
		{"post", `for i := 0; i < 2; env.Unsetenv("A") { _ = env.Environ(); i++ }; return true`, true},
		{"jump", `again: if env.Getenv("A") == "" { env.Setenv("A", "x"); goto again }; return true`, true},
		{"before", `a := env.Getenv("A"); env.Setenv("A", "x"); return a == ""`, false},
		{"read only", `for range 2 { if env.Getenv("A") == "" { return false } }; return true`, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := "package p\nimport env \"os\"\nfunc F() bool {\n" + tc.body + "\n}"
			_, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
			if tc.reject {
				if err == nil || !strings.Contains(err.Error(), "after os.Setenv or os.Unsetenv") {
					t.Fatalf("want environment rejection, got %v", err)
				}
			} else if err != nil {
				t.Fatal(err)
			}
		})
	}
}
