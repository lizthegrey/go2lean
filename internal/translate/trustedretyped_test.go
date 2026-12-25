package translate

import (
	"strings"
	"testing"
)

// TestTrustedRetypedNoBody checks that a trusted function cannot give back what a
// function with no body, which can be assembly, made of the memory of a parameter.
func TestTrustedRetypedNoBody(t *testing.T) {
	for _, body := range []string{"return view(s)", "b := view(s); return b"} {
		src := "package p\n\ntype S struct{ n uint64 }\n\nfunc view(s *S) []byte\n\n//lean:trusted\nfunc F(s *S) []byte { " + body + " }\n"
		_, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
		if want := "function F can put the memory of its parameter s, with another type, in its result"; err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: error = %v, want %q", body, err, want)
		}
	}
}
