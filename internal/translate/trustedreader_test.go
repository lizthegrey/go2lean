package translate

import (
	"strings"
	"testing"
)

// TestTrustedReader has trusted functions that give back a bytes.Reader with the slice of the caller,
// which writes the slice then (issue #1534), and some that only use one.
func TestTrustedReader(t *testing.T) {
	const imports = "bufio bytes compress/gzip encoding/binary encoding/json io net/http os/exec strings"
	const trusted = "//lean:trusted\n//lean:ensures true\n"
	const read = "\n\n//lean:requires len(s) == 1\n//lean:may_panic\nfunc F(s []byte) byte { r := K(s); s[0]++; b, _ := r.ReadByte(); return b }"
	const iface = "\n\n//lean:requires len(s) == 1\n//lean:may_panic\nfunc F(s []byte) { K(s); s[0]++ }"
	const field = "type T struct{ R *bytes.Reader }\n\n"
	const errs = "type E struct{ R *bytes.Reader }\n\nfunc (e *E) Error() string { return \"\" }\n\n" + trusted
	for _, tc := range []struct {
		code string
		bad  bool
	}{
		{trusted + "func K(s []byte) *bytes.Reader { return bytes.NewReader(s) }" + read, true},
		{trusted + "func K(s []byte) (r *bytes.Reader) { r = bytes.NewReader(s); return }" + read, true},
		{trusted + "func K(s []byte) *bytes.Reader { x := bytes.NewReader(s); return x }" + read, true},
		{trusted + "func K(s []byte) *bytes.Reader { return mk(s) }\n\n//lean:trusted\nfunc mk(s []byte) *bytes.Reader { return bytes.NewReader(s) }" + read, true},
		{trusted + "func K(s []byte) *bytes.Reader { c := make(chan *bytes.Reader, 1); c <- bytes.NewReader(s); return <-c }" + read, true},
		{trusted + "func K(s []byte) io.Reader { return bytes.NewReader(s) }" + iface, true},
		{trusted + "func K(s []byte) io.Reader { return bytes.NewReader(s) }\n\n//lean:trusted\nfunc Get(r io.Reader) *bytes.Reader { return r.(*bytes.Reader) }\n\n//lean:requires len(s) == 1\n//lean:may_panic\nfunc F(s []byte) byte { r := Get(K(s)); s[0]++; b, _ := r.ReadByte(); return b }", true},
		{trusted + "func K(s []byte) *bufio.Scanner { return bufio.NewScanner(bytes.NewReader(s)) }" + iface, true},
		{"type S struct{ b []byte }\n\n" + trusted + "//lean:requires s != nil\nfunc K(s *S) *bytes.Reader { return bytes.NewReader(s.b) }\n\n//lean:requires s != nil && len(s.b) == 1\n//lean:may_panic\nfunc F(s *S) byte { r := K(s); s.b[0]++; b, _ := r.ReadByte(); return b }", true},
		{field + trusted + "func K(s []byte) T { return T{bytes.NewReader(s)} }\n\n//lean:requires len(s) == 1\n//lean:may_panic\nfunc F(s []byte) byte { t := K(s); s[0]++; b, _ := t.R.ReadByte(); return b }", true},
		{field + trusted + "//lean:requires t != nil\nfunc K(t *T, s []byte) { t.R = bytes.NewReader(s) }", true},

		{trusted + "func K(s []byte) (r *bytes.Reader) { p := &r; *p = bytes.NewReader(s); return }" + read, true},
		{trusted + "func K(s []byte) (r *bytes.Reader) { p := &r; q := &p; **q = bytes.NewReader(s); return }" + read, true},
		{trusted + "func K(s []byte) (r *bytes.Reader) { set(&r, s); return }\n\n//lean:trusted\nfunc set(p **bytes.Reader, s []byte) { *p = bytes.NewReader(s) }" + read, true},
		{trusted + "func K(s []byte) (r *bytes.Reader) { defer func() { r = bytes.NewReader(s) }(); return nil }" + read, true},
		{trusted + "func K(s []byte) (r *bytes.Reader) { p := &r; *p = mk(s); return }\n\n//lean:trusted\nfunc mk(s []byte) *bytes.Reader { return bytes.NewReader(s) }" + read, true},
		{field + trusted + "func K(s []byte) (t T) { p := &t.R; *p = bytes.NewReader(s); return }\n\n//lean:requires len(s) == 1\n//lean:may_panic\nfunc F(s []byte) byte { t := K(s); s[0]++; b, _ := t.R.ReadByte(); return b }", true},
		{errs + "func K(s []byte) (n int, e error) { defer func() { e = &E{bytes.NewReader(s)} }(); return 1, nil }" + iface, true},
		{errs + "func K(s []byte) error { c := make(chan error, 1); c <- &E{bytes.NewReader(s)}; return <-c }" + iface, true},
		{errs + "func K(s []byte) (e error) { func() { e = &E{bytes.NewReader(s)} }(); return }" + iface, true},
		{errs + "func K(s []byte) (e error) { p := &e; *p = &E{bytes.NewReader(s)}; return }" + iface, true},
		{errs + "func K(s []byte) error { return &E{bytes.NewReader(s)} }" + iface, true},

		{"type E struct{ N int }\n\nfunc (e *E) Error() string { return \"\" }\n\n" + trusted + "func K(s []byte) (e error) { defer func() { if e != nil { e = &E{1} } }(); _, e = http.Post(\"a\", \"b\", bytes.NewReader(s)); return }" + iface, false},
		{trusted + "func K(s []byte) []byte { b, _ := io.ReadAll(bytes.NewReader(s)); return b }\n\n//lean:requires len(s) == 1\n//lean:may_panic\nfunc F(s []byte) byte { r := K(s); s[0]++; return r[0] }", false},
		{trusted + "func K(s []byte) []byte { z, _ := gzip.NewReader(bytes.NewReader(s)); b, _ := io.ReadAll(z); return b }\n\n//lean:requires len(s) == 1\n//lean:may_panic\nfunc F(s []byte) byte { r := K(s); s[0]++; return r[0] }", false},
		{trusted + "func K(s []byte) *bytes.Reader { return bytes.NewReader(bytes.Clone(s)) }" + read, false},
		{trusted + "func K(s []byte) *strings.Reader { return strings.NewReader(string(s)) }" + read, false},
		{trusted + "func K(s []byte) error { _, err := http.Post(\"a\", \"b\", bytes.NewReader(s)); return err }" + iface, false},
		{trusted + "func K(s []byte) (int, error) { r, err := http.NewRequest(\"POST\", \"b\", bytes.NewReader(s)); if err != nil { return 0, err }; resp, err := http.DefaultClient.Do(r); if err != nil { return 0, err }; return resp.StatusCode, nil }" + iface, false},
		{trusted + "func K(s []byte) ([]byte, error) { z, err := gzip.NewReader(bytes.NewReader(s)); if err != nil { return nil, err }; return io.ReadAll(z) }" + iface, false},
		{trusted + "func K(s []byte) (n uint32, err error) { err = binary.Read(bytes.NewReader(s), binary.LittleEndian, &n); return }" + iface, false},
		{trusted + "func K(s []byte) (n int, err error) { err = json.NewDecoder(bytes.NewReader(s)).Decode(&n); return }" + iface, false},
		{trusted + "func K(s []byte) error { c := exec.Command(\"a\"); c.Stdin = bytes.NewReader(s); return c.Run() }" + iface, false},
	} {
		src := "package p\n\n"
		for _, path := range strings.Fields(imports) {
			if name := path[strings.LastIndex(path, "/")+1:]; strings.Contains(tc.code, " "+name+".") || strings.Contains(tc.code, "*"+name+".") || strings.Contains(tc.code, "("+name+".") {
				src += "import \"" + path + "\"\n\n"
			}
		}
		_, err := Sources(map[string][]byte{"p.go": []byte(src + tc.code + "\n")}, Options{})
		if got := err != nil && (strings.Contains(err.Error(), "shares") || strings.Contains(err.Error(), "second name") || strings.Contains(err.Error(), "memory of its parameter")); got != tc.bad || !tc.bad && err != nil {
			t.Errorf("%s\n\terror = %v, want an error for the shared memory: %v", tc.code, err, tc.bad)
		}
	}
}
