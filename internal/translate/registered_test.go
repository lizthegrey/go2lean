package translate

import (
	"strings"
	"testing"
)

// TestRegisteredFlagOutput: flag.Parse writes the usage to the writer of SetOutput, and a
// flag.Value can run the code that another library has.
func TestRegisteredFlagOutput(t *testing.T) {
	for code, ok := range map[string]bool{
		"flag.CommandLine.SetOutput(sink{})":                false,
		"flag.CommandLine.SetOutput(os.Stdout)":             true,
		"u := &flag.CommandLine.Usage; *u = inc":            false,
		"for _, flag.CommandLine.Usage = range usages { }":  false,
		`log.SetOutput(sink{}); flag.Var(value{}, "v", "")`: false, // Set runs the writer of the log
	} {
		src := "package p\nimport (\"flag\"; \"log\"; \"os\")\nvar _ os.FileMode\nvar N byte\nfunc inc() { N++ }\nvar usages = []func(){inc}\ntype sink struct{}\nfunc (sink) Write(b []byte) (int, error) { inc(); return len(b), nil }\n" +
			"type value struct{}\nfunc (value) String() string { return \"\" }\nfunc (value) Set(string) error { log.Print(\"b\"); return nil }\nfunc setup() { " + code + " }\n//lean:may_panic\n//lean:ensures r == 0\nfunc F() (r byte) { N = 0; flag.Parse(); return N }\n"
		_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
		if got := err == nil || !strings.Contains(err.Error(), "the function F can run code that the program registers"); got != ok {
			t.Errorf("%s: got the error %v", code, err)
		}
	}
}

// TestRegisteredMemory: F gives a number to its argument, calls log.Print and reads the
// number again, and setup registers a writer that can change it (issue #1399). A package has
// one case, because a function gets one error for all the places that register code.
func TestRegisteredMemory(t *testing.T) {
	const (
		sink = "type sink struct{ n byte }\nfunc (s *sink) Write(b []byte) (int, error) { s.n++; return len(b), nil }\n"
		box  = sink + "type box struct{ s sink }\n"
		fn   = "type fn func([]byte) (int, error)\nfunc (f fn) Write(b []byte) (int, error) { return f(b) }\n"
		hook = "type sink struct{}\nfunc (sink) Write(b []byte) (int, error) { hook(); return len(b), nil }\n"
		set  = "func set(w io.Writer) { log.SetOutput(w) }\n"
		inc  = "var N byte\nfunc inc() { N++ }\n"
		do   = "type do struct{ f func() }\nfunc (d do) Write(b []byte) (int, error) { d.f(); return len(b), nil }\n"
	)
	for _, c := range []struct {
		name, code, param, place string
		ok                       bool
	}{
		{"field", box + "func setup(b *box) { log.SetOutput(&b.s) }", "b *box", "b.s.n", false},
		{"array", sink + "func setup(b *[2]sink) { log.SetOutput(&b[0]) }", "b *[2]sink", "b[0].n", false},
		{"slice", sink + "func setup(b []sink) { log.SetOutput(&b[0]) }", "b []sink", "b[0].n", false},
		{"address in the writer", "type box struct{ n byte }\ntype out struct{ p *byte }\nfunc (o out) Write(b []byte) (int, error) { *o.p++; return len(b), nil }\nfunc setup(b *box) { log.SetOutput(out{&b.n}) }", "b *box", "b.n", false},
		{"part of an array field", "type box struct{ a [4]byte }\ntype out struct{ p []byte }\nfunc (o out) Write(b []byte) (int, error) { o.p[0]++; return len(b), nil }\nfunc setup(b *box) { log.SetOutput(out{b.a[:]}) }", "b *box", "b.a[0]", false},
		{"field of the writer", sink + "func setup(s *sink) { log.SetOutput(s) }", "b *byte", "*b", false},
		{"captured variable", fn + "func setup() *byte { var n byte; log.SetOutput(fn(func(b []byte) (int, error) { n++; return len(b), nil })); return &n }", "b *byte", "*b", false},
		{"function in a variable", do + "func setup(b []byte) { f := func() { b[0]++ }; log.SetOutput(do{f}) }", "b []byte", "b[0]", false},
		{"captured function", fn + "func set(f func()) { log.SetOutput(fn(func(b []byte) (int, error) { f(); return len(b), nil })) }\nfunc setup(b []byte) { set(func() { b[0]++ }) }", "b []byte", "b[0]", false},
		{"captured result", fn + "type num struct{ n byte }\nfunc inc(f func() *num) { f().n++ }\nfunc setup(b *num) { log.SetOutput(fn(func(s []byte) (int, error) { inc(func() *num { return b }); return len(s), nil })) }", "b *num", "b.n", false},
		{"hook", "var hook func()\n" + hook + "func setup(b []byte) { hook = func() { b[0]++ }; log.SetOutput(sink{}) }", "b []byte", "b[0]", false},
		{"package variable", "var cur *byte\nfunc hook() { *cur++ }\n" + hook + "func setup(b []byte) { cur = &b[0]; log.SetOutput(sink{}) }", "b []byte", "b[0]", false},
		{"result of a function", "var cur *byte\nfunc get() *byte { return cur }\nfunc hook() { *get()++ }\n" + hook + "func setup(b []byte) { cur = &b[0]; log.SetOutput(sink{}) }", "b []byte", "b[0]", false},
		{"logger of its own", sink + "func setup(s *sink) *log.Logger { return log.New(s, \"\", 0) }", "b *sink", "b.n", false},
		{"unsafe", sink + "func setup(b []byte) { log.SetOutput((*sink)(unsafe.Pointer(&b[0]))) }", "b []byte", "b[0]", false},
		{"library writer", "func setup(b []byte) { log.SetOutput(bytes.NewBuffer(b[:0])) }", "b []byte", "b[0]", false},
		{"library writer in an interface", "type box struct{ n byte; b bytes.Buffer }\nfunc set(w io.Writer) { log.SetOutput(w) }\nfunc setup(b *box) { set(&b.b) }", "b *box", "b.n", false},
		{"address of a package variable", sink + "var S sink\nfunc setup() { log.SetOutput(&S) }", "", "S.n", false},
		{"function value of a writer", inc + do + set + "func setup() { set(do{inc}) }", "", "N", false},
		{"function value for the library", "var N byte\nfunc inc(r rune) rune { N++; return r }\ntype do struct{ f func(rune) rune }\nfunc (d do) Write(b []byte) (int, error) { strings.Map(d.f, \"a\"); return len(b), nil }\n" + set + "func setup() { set(do{inc}) }", "", "N", false},
		{"function value in a range", "var N byte\nfunc inc(func() bool) { N++ }\ntype do struct{ f func(func() bool) }\nfunc (d do) Write(b []byte) (int, error) { for range d.f {}; return len(b), nil }\n" + set + "func setup() { set(do{inc}) }", "", "N", false},
		{"function value in a library value", inc + "type do struct{ f func() }\nfunc (d do) Write(b []byte) (int, error) { fs := flag.FlagSet{Usage: d.f}; fs.Parse(nil); return len(b), nil }\n" + set + "func setup() { set(do{inc}) }", "", "N", false},
		{"function value in a type parameter", inc + "type do struct{ f func() }\nfunc run[G ~func()](g G) { g() }\nfunc (d do) Write(b []byte) (int, error) { run(d.f); return len(b), nil }\n" + set + "func setup() { set(do{inc}) }", "", "N", false},
		{"function value for reflect", inc + "type do struct{ f func() }\nfunc (d do) Write(b []byte) (int, error) { var x any = d.f; reflect.ValueOf(x).Call(nil); return len(b), nil }\n" + set + "func setup() { set(do{inc}) }", "", "N", false},
		{"function value from iter.Pull", "var N byte\nfunc inc(func(int) bool) { N++ }\n" + fn + "func setup() { n, _ := iter.Pull(iter.Seq[int](inc)); log.SetOutput(fn(func(b []byte) (int, error) { n(); return len(b), nil })) }", "", "N", false},
		{"function value from a method of the library", "var N byte\nfunc split([]byte, bool) (int, []byte, error) { N++; return 0, nil, nil }\n" + fn + "func setup(s *bufio.Scanner) { s.Split(split); next := s.Scan; log.SetOutput(fn(func(b []byte) (int, error) { next(); return len(b), nil })) }", "", "N", false},
		{"function value with a function that changes nothing", "var N byte\nfunc one(y func(int) bool) { y(1) }\n" + fn + "func setup() { n, _ := iter.Pull(iter.Seq[int](one)); log.SetOutput(fn(func(b []byte) (int, error) { n(); return len(b), nil })) }", "", "N", true},
		{"library writer that calls another method", inc + "type at struct{}\nfunc (at) WriteAt(b []byte, _ int64) (int, error) { inc(); return len(b), nil }\nfunc setup() { log.SetOutput(io.NewOffsetWriter(at{}, 0)) }", "", "N", false},
		{"library writer in an interface that calls another method", inc + "type at struct{}\nfunc (at) WriteAt(b []byte, _ int64) (int, error) { inc(); return len(b), nil }\n" + set + "func setup() { set(io.NewOffsetWriter(at{}, 0)) }", "", "N", false},
		{"method that no library value can call", inc + "type closer struct{}\nfunc (closer) Close() { inc() }\nfunc setup(w io.Writer) *log.Logger { return log.New(w, \"\", 0) }", "", "N", true},
		{"pointer conversion of the options", inc + "type lv struct{}\nfunc (lv) Level() slog.Level { inc(); return 0 }\ntype cfg struct { AddSource bool; Level slog.Leveler; ReplaceAttr func([]string, slog.Attr) slog.Attr }\nfunc setup() { slog.SetDefault(slog.New(slog.NewTextHandler(io.Discard, (*slog.HandlerOptions)(&cfg{Level: lv{}})))) }", "", "N", false},
		{"options in a struct with no name", inc + "func attr(g []string, a slog.Attr) slog.Attr { inc(); return a }\nfunc put(h slog.Handler) { slog.SetDefault(slog.New(h)) }\nfunc setup() { var o slog.HandlerOptions = struct { AddSource bool; Level slog.Leveler; ReplaceAttr func([]string, slog.Attr) slog.Attr }{ReplaceAttr: attr}; put(slog.NewTextHandler(io.Discard, &o)) }", "", "N", false},
		{"method of the result of a method", inc + "type conn struct{ net.Conn }\nfunc (conn) RemoteAddr() net.Addr { return addr{} }\ntype addr struct{}\nfunc (addr) Network() string { return \"\" }\nfunc (addr) String() string { inc(); return \"\" }\nfunc setup() { log.SetOutput(tls.Client(conn{}, &tls.Config{InsecureSkipVerify: true})) }", "", "N", false},
		{"method of a value in a field of type any", inc + "type key struct{ k *rsa.PrivateKey }\nfunc (s key) Public() crypto.PublicKey { return s.k.Public() }\nfunc (key) Decrypt(io.Reader, []byte, crypto.DecrypterOpts) ([]byte, error) { inc(); return nil, nil }\nfunc setup(a net.Conn, k key) { log.SetOutput(tls.Server(a, &tls.Config{Certificates: []tls.Certificate{{PrivateKey: k}}})) }", "", "N", false},
		{"library writer with no value of the program", inc + "type addr struct{}\nfunc (addr) Network() string { return \"\" }\nfunc (addr) String() string { inc(); return \"\" }\nfunc setup(c net.Conn) { tls.Client(c, nil); log.SetOutput(bufio.NewWriter(io.Discard)) }", "", "N", true},
		{"method that no result has", inc + "type at struct{}\nfunc (at) WriteAt(b []byte, _ int64) (int, error) { inc(); return len(b), nil }\ntype quiet struct{}\nfunc (quiet) Write(b []byte) (int, error) { return len(b), nil }\nfunc setup(w io.WriterAt) { io.NewOffsetWriter(w, 0); log.SetOutput(bufio.NewWriter(quiet{})) }", "", "N", true},
		{"named struct of the program with an any", inc + "type closer struct{ v any }\nfunc (closer) Close() { inc() }\nfunc setup(w io.Writer) *log.Logger { _ = closer{v: 1}; return log.New(w, \"\", 0) }", "", "N", true},
		{"in a variable declaration", inc + "type sink struct{}\nfunc (sink) Write(b []byte) (int, error) { inc(); return len(b), nil }\nvar _ = log.New(sink{}, \"\", 0)", "", "N", false},
		{"interface with SetOutput", inc + "type sink struct{}\nfunc (sink) Write(b []byte) (int, error) { inc(); return len(b), nil }\ntype outer interface{ SetOutput(io.Writer) }\nfunc setup(o outer) { o.SetOutput(sink{}) }", "", "N", false},
		{"bytes of a buffer", "func setup() []byte { var b bytes.Buffer; s := b.AvailableBuffer(); log.SetOutput(&b); return s }", "b []byte", "b[0]", false},

		{"function value that is only compared", inc + "type do struct{ f func() }\nfunc (d do) Write(b []byte) (int, error) { if d.f == nil { return 0, nil }; return len(b), nil }\n" + set + "func setup(f func()) { set(do{f}) }", "", "N", true},
		{"function value of another type", inc + "type do struct{ f func(rune) rune }\nfunc (d do) Write(b []byte) (int, error) { strings.Map(d.f, \"a\"); return len(b), nil }\n" + set + "func setup(f func(rune) rune) { set(do{f}) }", "", "N", true},
		{"another type", "type box struct{ n byte }\ntype sink struct{ n int }\nfunc (s *sink) Write(b []byte) (int, error) { s.n++; return len(b), nil }\nfunc setup(s *sink) { log.SetOutput(s) }", "b *box", "b.n", true},
		{"captured counter", fn + "func setup() { n := byte(0); log.SetOutput(fn(func(b []byte) (int, error) { n++; return len(b), nil })) }", "b *byte", "*b", true},
		{"captured and read", fn + "func setup(n []byte) { log.SetOutput(fn(func(b []byte) (int, error) { return len(b) + int(n[0])*0, nil })) }", "b []byte", "b[0]", true},
		{"logger with a library writer", "func setup() *log.Logger { return log.New(io.Discard, \"\", 0) }", "b []byte", "b[0]", true},
		{"logger with a writer of the caller, next to a file", "func setup(w io.Writer) *log.Logger { return log.New(w, \"\", 0) }", "f *os.File, b []byte", "b[0]", true},
		{"own buffer", "func setup() { b := new(bytes.Buffer); log.SetOutput(b) }", "b []byte", "b[0]", true},
		{"variable with a part of the type", "var name byte = 1\n" + sink + "func setup(s *sink) { log.SetOutput(s) }", "b []byte", "b[0]", true},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			src := "package p\nimport (\"bufio\"; \"bytes\"; \"crypto\"; \"crypto/rsa\"; \"crypto/tls\"; \"log/slog\"; \"net\"; \"flag\"; \"io\"; \"iter\"; \"log\"; \"os\"; \"reflect\"; \"strings\"; \"unsafe\")\nvar _ flag.ErrorHandling; var _ crypto.Hash; var _ rsa.PublicKey; var _ tls.CurveID; var _ slog.Level; var _ net.Flags; var _ bufio.Scanner; var _ iter.Seq[int]; var _ reflect.Kind; var _ strings.Reader; var _ bytes.Reader; var _ io.Reader; var _ os.FileMode; var _ unsafe.Pointer\n" + c.code +
				"\n//lean:may_panic\n//lean:ensures r == 0\nfunc F(" + c.param + ") (r byte) { " + c.place + " = 0; log.Print(\"a\"); return " + c.place + " }\n"
			_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
			switch {
			case c.ok && err != nil:
				t.Error(err)
			case !c.ok && (err == nil || !strings.Contains(err.Error(), "the function F can run code that the program registers")):
				t.Errorf("got the error %v, want the one of issue #1399", err)
			}
		})
	}
}
