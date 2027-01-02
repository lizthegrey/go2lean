package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestTrustedLibraryValue has a trusted function that gives a //lean:heap node to a function
// value, and tells if the value can be a function of the standard library, or of a package that
// this one does not see. Then the model knows nothing of the node after the call (issue #1166).
func TestTrustedLibraryValue(t *testing.T) {
	const head = "\n//lean:heap\ntype P struct{ N int }\n\n//lean:trusted\n//lean:requires p != nil\n//lean:ensures true\nfunc T(p *P) { f := own; f(p) }\n\nfunc own(any) error { return nil }\n"
	dir := writeFiles(t, map[string]string{
		"go.mod":   "module m\n\ngo 1.24\n",
		"dep/d.go": "package dep\n\nfunc N() int { return 1 }\n",
		"p/p.go":   "package p\n" + head,
		"q/q.go":   "package q\n\nimport \"encoding/json\"\n\nvar _ = json.NewDecoder(nil).Decode\n" + head,
		"r/r.go":   "package r\n\nimport \"m/dep\"\n\nvar _ = dep.N()\n" + head,
		"s/s.go":   "package s\n\nimport \"strconv\"\n\nvar _ = strconv.Itoa\n" + head,
	})
	for p, lib := range map[string]bool{"p": false, "q": true, "r": true, "s": false} {
		b, err := Dir(filepath.Join(dir, p), Options{})
		if err != nil {
			t.Errorf("%s: %v", p, err)
			continue
		}
		if got := strings.Contains(b.Gen, "HeapM"); got != lib {
			t.Errorf("%s: the model of T can change the node: %v, want %v", p, got, lib)
		}
	}
}

// TestTrustedLibraryInterface has a trusted function that gives a node to a method of an
// interface of the package, and tells if a value of the library can be in the interface.
func TestTrustedLibraryInterface(t *testing.T) {
	const own = "type own struct{}\n\nfunc (own) Decode(any) error { return nil }\n"
	for _, tc := range []struct {
		decl, body string
		lib        bool
	}{
		{"", "var d interface{ Decode(any) error } = json.NewDecoder(strings.NewReader(`{\"N\":40}`)); d.Decode(p)", true},
		{"type D interface{ Decode(any) error }\n", "var d D = json.NewDecoder(strings.NewReader(`{\"N\":40}`)); d.Decode(p)", true},
		{"type D interface{ Decode(any) error }\n", "var d D = json.NewDecoder(strings.NewReader(`{\"N\":40}`)); f := d.Decode; f(p)", true},
		{"type D interface{ Decode(any) error }\n", "var d D = json.NewDecoder(strings.NewReader(`{\"N\":40}`)); D.Decode(d, p)", true},
		{"type D interface{ Decode(any) error }\n", "var d D = json.NewDecoder(strings.NewReader(`{\"N\":40}`)); f := D.Decode; f(d, p)", true},
		{"type D interface{ Decode(any) error }\n\ntype S struct{ *json.Decoder }\n", "var d D = S{json.NewDecoder(strings.NewReader(`{\"N\":40}`))}; d.Decode(p)", true},
		{"type D interface{ Decode(any) error }\n\nfunc dec[X D](d X, p *P) { d.Decode(p) }\n", "dec(json.NewDecoder(strings.NewReader(`{\"N\":40}`)), p)", true},
		{"type D interface{ Decode(any) error }\n\nfunc hidden() any { return nil }\n", "d, ok := hidden().(D); if ok { d.Decode(p) }", true},
		{own, "var d interface{ Decode(any) error } = own{}; d.Decode(p)", false},
		{"type D interface{ Decode(any) error }\n\n" + own, "var d D = own{}; f := d.Decode; f(p)", false},
	} {
		src := "package p\n\nimport (\n\t\"encoding/json\"\n\t\"strings\"\n)\n\nvar (\n\t_ = json.Valid\n\t_ = strings.Clone\n)\n\n//lean:heap\ntype P struct{ N int }\n\n" + tc.decl +
			"\n//lean:trusted\n//lean:requires p != nil\n//lean:ensures true\nfunc T(p *P) { " + tc.body + " }\n"
		r, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
		if err != nil {
			if !tc.lib {
				t.Errorf("%s: %v", tc.body, err)
			}
			continue
		}
		if got := strings.Contains(r.Gen, "opaque T (p : (Option (Ref P))) : (HeapM Mem)"); got != tc.lib {
			t.Errorf("%s: the model of T can change the node: %v, want %v", tc.body, got, tc.lib)
		}
	}
}
