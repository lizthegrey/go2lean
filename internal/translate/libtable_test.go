package translate

import (
	"regexp"
	"strings"
	"testing"
)

// TestLibraryTable: F calls the trusted function T, or log.Print, and the program puts code
// that changes N in a table of the library (issue #1438). A package has one case, because a
// function gets one error for all the places that register code.
func TestLibraryTable(t *testing.T) {
	const (
		value = "func inc() any { N++; return 1 }\n"
		read  = "func get() any { return N }\n"
		trip  = "type rt struct{}\nfunc (rt) RoundTrip(*http.Request) (*http.Response, error) { N++; return nil, nil }\n"
		hand  = "func hand(http.ResponseWriter, *http.Request) { N++ }\n"
		drv   = "type drv struct{}\nfunc (drv) Open(string) (driver.Conn, error) { return conn{}, nil }\ntype conn struct{ driver.Conn }\nfunc (conn) Close() error { N++; return nil }\n"
		image = "func dec(io.Reader) (image.Image, error) { N++; return nil, nil }\nfunc cfg(io.Reader) (image.Config, error) { return image.Config{}, nil }\n"
		sink  = "type sink struct{}\nfunc (sink) Write(b []byte) (int, error) { "
		wrote = "; return len(b), nil }\n"
		set   = "func set(w io.Writer) { log.SetOutput(w) }\n"
		do    = "type do struct{ f func(); n int }\nfunc (d do) Write(b []byte) (int, error) { d.f()" + wrote
		opts  = "func setup(o *slog.HandlerOptions) { slog.SetDefault(slog.New(slog.NewTextHandler(io.Discard, o))) }\n"
		mux   = "http.DefaultServeMux.ServeHTTP(httptest.NewRecorder(), httptest.NewRequest(\"GET\", \"/\", nil))"
	)
	for _, c := range []struct {
		name, code, body string // the body of T; F calls log.Print if it is ""
		ok               bool
	}{
		{"expvar", value + `func init() { expvar.Publish("x", expvar.Func(inc)) }`, `_ = expvar.Get("x").String()`, false},
		{"expvar in Do", value + `func init() { expvar.Publish("x", expvar.Func(inc)) }`, `expvar.Do(func(k expvar.KeyValue) { _ = k.Value.String() })`, false},
		{"expvar in a variable", value + `func init() { expvar.Publish("x", expvar.Func(inc)) }`, `g := expvar.Get; _ = g("x").String()`, false},
		{"expvar with a method", "type v struct{}\nfunc (v) String() string { N++; return \"\" }\n" + `func init() { expvar.Publish("x", v{}) }`, `_ = expvar.Get("x").String()`, false},
		{"expvar of a map", "type v struct{}\nfunc (v) String() string { N++; return \"\" }\n" + `func setup(m *expvar.Map) { m.Set("x", v{}) }`, `_ = expvar.Get("m").String()`, false},
		{"expvar of a new map", "type v struct{}\nfunc (v) String() string { N++; return \"\" }\nfunc setup(m *expvar.Map) { m.Set(\"x\", v{}) }", "_ = new(expvar.Map).String()", false},
		{"image", image + `func init() { image.RegisterFormat("a", "a", dec, cfg) }`, `image.Decode(strings.NewReader("ab"))`, false},
		{"hash", "func sum() hash.Hash { N++; return nil }\nfunc init() { crypto.RegisterHash(crypto.MD4, sum) }", "crypto.MD4.New()", false},
		{"hash of a signature", "func sum() hash.Hash { N++; return nil }\nfunc init() { crypto.RegisterHash(crypto.MD4, sum) }", "rsa.SignPSS(nil, nil, crypto.MD4, nil, nil)", false},
		{"sql", drv + `func init() { sql.Register("d", drv{}) }`, `db, _ := sql.Open("d", ""); db.Ping()`, false},
		{"hash that writes", "type h struct{ hash.Hash }\nfunc (h) Sum([]byte) []byte { N++; return nil }\nfunc sum() hash.Hash { return h{} }\nfunc init() { crypto.RegisterHash(crypto.MD4, sum) }", "rsa.SignPSS(nil, nil, crypto.MD4, nil, nil)", false},
		{"expvar with JSON", "type v struct{}\nfunc (v) MarshalJSON() ([]byte, error) { N++; return nil, nil }\nfunc get() any { return v{} }\n" + `func init() { expvar.Publish("x", expvar.Func(get)) }`, `_ = expvar.Get("x").String()`, false},
		{"zip", "func zd(io.Reader) io.ReadCloser { N++; return nil }\nfunc init() { zip.RegisterDecompressor(9, zd) }", `r, _ := zip.NewReader(strings.NewReader("a"), 1); r.Open("a")`, false},
		{"rpc", "type Sv struct{}\nfunc (Sv) Hit(a int, r *int) error { N++; return nil }\nfunc init() { rpc.Register(Sv{}) }", `c, _ := rpc.Dial("tcp", "a"); c.Call("Sv.Hit", 1, nil)`, false},
		{"transport", trip + "func init() { http.DefaultTransport = rt{} }", `http.Get("http://a")`, false},
		{"transport of the client", trip + "func init() { http.DefaultClient.Transport = rt{} }", `http.Get("http://a")`, false},
		{"client", trip + "func init() { http.DefaultClient = &http.Client{Transport: rt{}} }", `http.Get("http://a")`, false},
		{"client in a variable", trip + "func setup() { c := http.DefaultClient; c.Transport = rt{} }", `http.Get("http://a")`, false},
		{"method of a client", trip + "func init() { http.DefaultTransport = rt{} }", `new(http.Client).Get("http://a")`, false},
		{"field of a transport", "func proxy(*http.Request) (*url.URL, error) { N++; return nil, nil }\nfunc setup(t *http.Transport) { t.Proxy = proxy }", `http.Get("http://a")`, false},
		{"address of the transport", trip + "func setup() { p := &http.DefaultTransport; *p = rt{} }", `http.Get("http://a")`, false},
		{"function of the transport", "func proxy(*http.Request) (*url.URL, error) { N++; return nil, nil }\nfunc setup() { http.DefaultTransport.(*http.Transport).Proxy = proxy }", `http.Get("http://a")`, false},
		{"transport of a proxy", trip + "func init() { http.DefaultTransport = rt{} }", `new(httputil.ReverseProxy).ServeHTTP(nil, nil)`, false},
		{"mux", hand + `func init() { http.HandleFunc("/", hand) }`, mux, false},
		{"default mux", hand + `func setup() { m := http.DefaultServeMux; m.HandleFunc("/", hand) }`, mux, false},
		{"connection of the transport", "type cn struct{ net.Conn }\nfunc (cn) SetDeadline(time.Time) error { N++; return nil }\nfunc dial(context.Context, string, string) (net.Conn, error) { return cn{}, nil }\nfunc init() { http.DefaultTransport.(*http.Transport).DialContext = dial }", `http.Get("http://a")`, false},
		{"mux as a handler", hand + `func init() { http.HandleFunc("/", hand) }`, "var h http.Handler = http.DefaultServeMux; h.ServeHTTP(nil, nil)", false},
		{"mux as a handler of the program", "type handler interface{ ServeHTTP(http.ResponseWriter, *http.Request) }\n" + hand + `func init() { http.HandleFunc("/", hand) }`, "var h handler = http.DefaultServeMux; h.ServeHTTP(nil, nil)", false},
		{"handler of a mux", hand + `func init() { http.HandleFunc("/", hand) }`, "h, _ := http.DefaultServeMux.Handler(nil); h.ServeHTTP(nil, nil)", false},
		{"mux in a handler", hand + `func init() { http.HandleFunc("/", hand) }`, `http.StripPrefix("", http.DefaultServeMux).ServeHTTP(nil, nil)`, false},
		{"mux in a function", hand + `func init() { http.HandleFunc("/", hand) }`, `f := http.DefaultServeMux.ServeHTTP; f(nil, nil)`, false},
		{"client in an interface", "type doer interface{ Do(*http.Request) (*http.Response, error) }\nvar d doer = http.DefaultClient\n" + trip + "func init() { http.DefaultTransport = rt{} }", "d.Do(nil)", false},
		{"transport in an interface", trip + "func setup(t *http.Transport) { t.Proxy = nil; http.DefaultTransport = rt{} }", "http.DefaultTransport.RoundTrip(nil)", false},
		{"database in an interface", "type querier interface{ Query(string, ...any) (*sql.Rows, error) }\nvar q querier\n" + drv + `func init() { sql.Register("d", drv{}); d, _ := sql.Open("d", ""); q = d }`, `q.Query("a")`, false},
		{"decrypter", "func sum() hash.Hash { N++; return nil }\nfunc init() { crypto.RegisterHash(crypto.MD4, sum) }\nvar s crypto.Decrypter", "s.Decrypt(nil, nil, nil)", false},
		{"signer", "func sum() hash.Hash { N++; return nil }\nfunc init() { crypto.RegisterHash(crypto.MD4, sum) }\nvar s crypto.Signer", "s.Sign(nil, nil, crypto.MD4)", false},
		{"file system", "func zd(io.Reader) io.ReadCloser { N++; return nil }\nfunc init() { zip.RegisterDecompressor(9, zd) }\nvar f fs.FS", `f.Open("a")`, false},
		{"rpc in an interface", "type Sv struct{}\nfunc (Sv) Hit(a int, r *int) error { N++; return nil }\nfunc init() { rpc.Register(Sv{}) }\nvar c interface{ Call(string, any, any) error }", `c.Call("Sv.Hit", 1, nil)`, false},
		{"expvar in an interface", value + `func init() { expvar.Publish("x", expvar.Func(inc)) }` + "\nvar s fmt.Stringer", "_ = s.String()", false},
		{"resolver", "func dial(context.Context, string, string) (net.Conn, error) { N++; return nil, nil }\nfunc init() { net.DefaultResolver = &net.Resolver{PreferGo: true, Dial: dial} }", `net.LookupHost("a")`, false},
		{"field of the resolver", "func dial(context.Context, string, string) (net.Conn, error) { N++; return nil, nil }\nfunc setup() { r := net.DefaultResolver; r.Dial = dial }", `http.Get("http://a")`, false},
		{"resolver in an interface", "func dial(context.Context, string, string) (net.Conn, error) { N++; return nil, nil }\nfunc init() { net.DefaultResolver = &net.Resolver{PreferGo: true, Dial: dial} }", `var d interface{ Dial(string, string) (net.Conn, error) } = new(net.Dialer); d.Dial("tcp", "a:1")`, false},
		{"resolver of a server", "func dial(context.Context, string, string) (net.Conn, error) { N++; return nil, nil }\nfunc init() { net.DefaultResolver = &net.Resolver{PreferGo: true, Dial: dial} }", `http.ListenAndServe("a:1", nil)`, false},
		{"resolver of textproto", "func dial(context.Context, string, string) (net.Conn, error) { N++; return nil, nil }\nfunc init() { net.DefaultResolver = &net.Resolver{PreferGo: true, Dial: dial} }", `textproto.Dial("tcp", "a:1")`, false},
		{"resolver of jsonrpc", "func dial(context.Context, string, string) (net.Conn, error) { N++; return nil, nil }\nfunc init() { net.DefaultResolver = &net.Resolver{PreferGo: true, Dial: dial} }", `jsonrpc.Dial("tcp", "a:1")`, false},
		{"resolver of syslog", "func dial(context.Context, string, string) (net.Conn, error) { N++; return nil, nil }\nfunc init() { net.DefaultResolver = &net.Resolver{PreferGo: true, Dial: dial} }", `syslog.Dial("tcp", "a:1", 0, "")`, false},
		{"server", hand + `func init() { http.HandleFunc("/", hand) }`, `http.ListenAndServe("", nil)`, false},
		{"server of a test", hand + `func init() { http.HandleFunc("/", hand) }`, `httptest.NewServer(http.DefaultServeMux)`, false},
		{"in the writer of the log", value + sink + `_ = expvar.Get("x").String()` + wrote + `func init() { expvar.Publish("x", expvar.Func(inc)); log.SetOutput(sink{}) }`, "", false},

		{"expvar that reads", read + `func init() { expvar.Publish("x", expvar.Func(get)) }`, `_ = expvar.Get("x").String()`, true},
		{"another table", hand + `func init() { http.HandleFunc("/", hand) }`, `http.Get("http://a")`, true},
		{"no table", trip + "func setup() rt { return rt{} }", `http.Get("http://a")`, true},
		{"time limit", "func inc() { N++ }\nfunc setup() { http.DefaultClient.Timeout = 5 }", `http.Get("http://a")`, true},
		{"handler next to another", "type a struct{}\nfunc (a) ServeHTTP(http.ResponseWriter, *http.Request) {}\ntype b struct{}\nfunc (b) ServeHTTP(http.ResponseWriter, *http.Request) { N++ }\nfunc init() { http.Handle(\"/\", a{}) }", mux, true},
		{"address with a resolver", "func dial(context.Context, string, string) (net.Conn, error) { N++; return nil, nil }\nfunc init() { net.DefaultResolver = &net.Resolver{PreferGo: true, Dial: dial} }", `net.JoinHostPort("a", "1")`, true},
		{"number", value + `func init() { expvar.Publish("x", expvar.Func(inc)) }`, "new(expvar.Int).Add(1)", true},
		{"text of a number", value + `func init() { expvar.Publish("x", expvar.Func(inc)) }`, "_ = new(expvar.Int).String()", true},
		{"only another entry", "func zd(io.Reader) io.ReadCloser { N++; return nil }\nfunc init() { zip.RegisterDecompressor(9, zd) }", "zip.RegisterDecompressor(8, nil)", true},
		{"writer that reads", read + sink + `_ = expvar.Get("x").String()` + wrote + `func init() { expvar.Publish("x", expvar.Func(get)); log.SetOutput(sink{}) }`, "", true},

		// The rest of the list of issue #1438.
		{"options of a handler", "func rep(_ []string, a slog.Attr) slog.Attr { N++; return a }\n" + opts + "func init() { setup(&slog.HandlerOptions{ReplaceAttr: rep}) }", "", false},
		{"level with no field name", "type lv struct{}\nfunc (lv) Level() slog.Level { N++; return 0 }\n" + opts + "func init() { setup(&slog.HandlerOptions{false, lv{}, nil}) }", "", false},
		{"method value", "type S struct{}\nfunc (S) hit() { N++ }\n" + do + set + "func init() { set(do{S{}.hit, 0}) }", "", false},
		{"function literal", do + set + "func setup() { set(do{func() { N++ }, 0}) }", "", false},
		{"method value of the library", sink + "N++" + wrote + do + "func init() { log.SetOutput(do{csv.NewWriter(sink{}).Flush, 0}) }", "", false},
		{"only a comparison", "type S struct{}\nfunc (S) hit() { N++ }\ntype do struct{ f func(); n int }\nfunc (d do) Write(b []byte) (int, error) { if d.f == nil { return 0, nil }; return len(b), nil }\nfunc init() { log.SetOutput(do{}) }", "", true},
		{"only another field", "type S struct{}\nfunc (S) hit() { N++ }\ntype do struct{ in struct{ f func(); n int } }\nfunc (d do) Write(b []byte) (int, error) { return d.in.n, nil }\nfunc init() { log.SetOutput(do{}) }", "", true},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			call := `log.Print("a")`
			if c.body != "" {
				c.code += "\n//lean:trusted\nfunc T() { " + c.body + " }"
				call = "T()"
			}
			src := "var N byte\n" + c.code + "\n//lean:may_panic\n//lean:ensures r == 0\nfunc F() (r byte) { N = 0; " + call + "; return N }\n"
			imports := "package p\n"
			for _, p := range []string{"archive/zip", "context", "crypto", "crypto/rsa", "database/sql", "database/sql/driver", "encoding/csv", "expvar", "fmt", "hash", "image", "io", "io/fs", "log", "log/slog", "log/syslog", "net", "net/http", "net/http/httptest", "net/http/httputil", "net/rpc", "net/rpc/jsonrpc", "net/textproto", "net/url", "strings", "time"} {
				if regexp.MustCompile(`\b` + p[strings.LastIndex(p, "/")+1:] + `\.[A-Z]`).MatchString(src) {
					imports += "import \"" + p + "\"\n"
				}
			}
			_, err := Sources(map[string][]byte{"p.go": []byte(imports + src)}, Options{})
			switch {
			case c.ok && err != nil:
				t.Error(err)
			case !c.ok && (err == nil || !strings.Contains(err.Error(), "the function F can run code that the program registers")):
				t.Errorf("got the error %v, want the one of issue #1438", err)
			}
		})
	}
}
