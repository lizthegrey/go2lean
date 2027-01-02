package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestHeapDecode has a method of the type of a field of a //lean:heap node, which the
// library runs in a trusted function, and tells if the field can have memory of other code
// after the call (issue #1165).
func TestHeapDecode(t *testing.T) {
	const decode, text = "func (x *BS) UnmarshalJSON(b []byte) error", "func (x *BS) UnmarshalText(b []byte) error"
	for _, tc := range []struct {
		method string
		bad    bool
	}{
		{decode + " { *x = b; return nil }", true},
		{text + " { *x = b; return nil }", true},
		{decode + " { *x = b[1:]; return nil }", true},
		{decode + " { c := b; *x = BS(c); return nil }", true},
		{decode + " { y := x; *y = b; return nil }", true},
		{decode + " { set(x, b); return nil }\n\nfunc set(x *BS, b []byte) { *x = b }", true},
		{decode + " { *x = shared; return nil }", true},
		{decode + " { *x = get(); return nil }\n\nfunc get() BS { return shared }", true},
		{decode + " { shared = *x; return nil }", true},
		{decode + " { f := func() { *x = b }; f(); return nil }", true},
		{decode + " { *x = bytes.TrimSpace(b); return nil }", true},
		{decode + " { r := &R{}; bytes.NewBuffer(b).WriteTo(r); *x = r.b; return nil }\n\ntype R struct{ b []byte }\n\nfunc (r *R) Write(b []byte) (int, error) { r.b = b; return len(b), nil }", true},
		{decode + " { r := &R{}; fmt.Fprint(r, string(b)); *x = r.b; return nil }\n\ntype R struct{ b []byte }\n\nfunc (r *R) Write(b []byte) (int, error) { r.b = b; return len(b), nil }", true},
		{decode + " { r := &R{}; var w io.Writer = r; bytes.NewBuffer(b).WriteTo(w); *x = r.b; return nil }\n\ntype R struct{ b []byte }\n\nfunc (r *R) Write(b []byte) (int, error) { r.b = b; return len(b), nil }", true},
		{decode + " { r := &R{}; bytes.NewBuffer(b).WriteTo(struct{ io.Writer }{r}); *x = r.b; return nil }\n\ntype R struct{ b []byte }\n\nfunc (r *R) Write(b []byte) (int, error) { r.b = b; return len(b), nil }", true},
		{decode + " { r := &Q{}; l := io.LimitedReader{R: r, N: 9}; l.Read(b); *x = r.b; return nil }\n\ntype Q struct{ b []byte }\n\nfunc (r *Q) Read(b []byte) (int, error) { r.b = b; return len(b), nil }", true},
		{decode + " { var l io.LimitedReader; r := &Q{}; l.N = 9; l.R = r; l.Read(b); *x = r.b; return nil }\n\ntype Q struct{ b []byte }\n\nfunc (r *Q) Read(b []byte) (int, error) { r.b = b; return len(b), nil }", true},
		{decode + " { var w io.Writer = x; bytes.NewBuffer(b).WriteTo(w); return nil }\n\nfunc (x *BS) Write(b []byte) (int, error) { *x = b; return len(b), nil }", true},
		{decode + " { bytes.NewBuffer(b).WriteTo(x); return nil }\n\nfunc (x *BS) Write(b []byte) (int, error) { *x = b; return len(b), nil }", true},
		{decode + " { *x = BS(flag.Args()[0]); return nil }", true},
		{"func (x *BS) Scan(s any) error { *x = s.([]byte); return nil }", true},

		{decode + " { *x = slices.Clone(b); return nil }", false},
		{decode + " { *x = append((*x)[:0], b...); return nil }", false},
		{decode + " { *x = append(BS(nil), b...); return nil }", false},
		{decode + " { *x = make(BS, len(b)); copy(*x, b); return nil }", false},
		{decode + " { *x = nil; return errors.New(\"a\") }", false},
		{text + " { *x = BS(string(b)); return nil }", false},
		{decode + " { var s string; if err := json.Unmarshal(b, &s); err != nil { return err }; *x = BS(s); return nil }", false},
		{decode + " { type plain BS; return json.Unmarshal(b, (*plain)(x)) }", false},
		{decode + " { v := struct{ A []byte }{}; if err := json.Unmarshal(b, &v); err != nil { return fmt.Errorf(\"bs: %w\", err) }; *x = v.A; return nil }", false},
	} {
		t.Run(tc.method, func(t *testing.T) {
			t.Parallel()
			src := `package p

import (
	"bytes"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"slices"
)

var (
	_ = bytes.Equal
	_ = errors.New
	_ = flag.Args
	_ = io.EOF
	_ = slices.Clone[[]byte]
)

type BS []byte

` + tc.method + `

//lean:heap
type P struct {
	N int
	B BS
}

//lean:trusted
//lean:requires p != nil
//lean:ensures true
func T(p *P, d []byte) { json.Unmarshal(d, p); fmt.Sscan(string(d), p) }
`
			if strings.Contains(tc.method, "shared") {
				src += "\nvar shared BS\n"
			}
			_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
			if tc.bad && (err == nil || !strings.Contains(err.Error(), "a second name")) || !tc.bad && err != nil {
				t.Errorf("error = %v, want an error: %v", err, tc.bad)
			}
		})
	}
}

// TestHeapDecodeDep has the method in another package of the program.
func TestHeapDecodeDep(t *testing.T) {
	p := func(ty string) string {
		return "package p\n\nimport (\n\t\"encoding/json\"\n\n\t\"m/dep\"\n)\n\n//lean:heap\ntype P struct {\n\tN int\n\tB dep." + ty + "\n}\n\n//lean:trusted\n//lean:requires p != nil\n//lean:ensures true\nfunc T(p *P, d []byte) { json.Unmarshal(d, p) }\n"
	}
	dir := writeFiles(t, map[string]string{
		"go.mod":   "module m\n\ngo 1.24\n",
		"dep/d.go": "package dep\n\ntype BS []byte\n\nfunc (x *BS) UnmarshalJSON(b []byte) error { *x = b; return nil }\n\ntype N int\n\nfunc (x *N) UnmarshalJSON(b []byte) error { *x = N(len(b)); return nil }\n\ntype Plain []byte\n",
		"p/p.go":   p("BS"), "q/p.go": p("N"), "r/p.go": p("Plain"),
	})
	for d, bad := range map[string]bool{"p": true, "q": false, "r": false} {
		_, err := Dir(filepath.Join(dir, d), Options{})
		if bad && (err == nil || !strings.Contains(err.Error(), "a second name")) || !bad && err != nil {
			t.Errorf("%s: error = %v, want an error: %v", d, err, bad)
		}
	}
}
