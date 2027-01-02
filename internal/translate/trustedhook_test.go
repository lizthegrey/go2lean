package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestTrustedHook has trusted functions that give net/http code of the program, which it can run after
// they returned (issues #1681 and #1686), and some with code that it runs before that.
func TestTrustedHook(t *testing.T) {
	const dep = "package dep\n\nimport (\n\t\"io\"\n\t\"net/http\"\n\t\"time\"\n)\n\ntype T struct{ P *int; B []byte }\n\nfunc (t T) RoundTrip(r *http.Request) (*http.Response, error) { go func() { *t.P = 7 }(); return nil, io.EOF }\n\ntype Q struct{ P *int }\n\nfunc (t Q) RoundTrip(r *http.Request) (*http.Response, error) { *t.P = 7; return nil, io.EOF }\n\nfunc New(p *int) *http.Client { return &http.Client{Transport: T{P: p}} }\n\nfunc Plain() *http.Client { return &http.Client{Timeout: time.Second} }\n\nfunc Get(rt http.RoundTripper, u string) { c := &http.Client{Transport: rt}; c.Get(u) }\n\ntype G interface{ Get(string) (*http.Response, error) }\n\nfunc NewG(p *int) G { return New(p) }\n\nfunc NewQ(p *int) *http.Client { return &http.Client{Transport: Q{P: p}} }\n"
	const w = "type W struct{ n int }\n\n//lean:trusted\n//lean:requires w != nil\n//lean:ensures w != nil\nfunc Send(w *W, u string) { "
	const b = "//lean:trusted\n//lean:ensures true\nfunc Send(b []byte, u string) error { "
	const st = "var n int\n\nfunc Inc() { n++ }\n\nfunc N() int { return n }\n\n//lean:trusted\n//lean:ensures true\nfunc Send(u string) { "
	const dial = "DialContext: func(c context.Context, a, b string) (net.Conn, error) { w.n = 7; return nil, c.Err() }"
	for _, c := range []struct {
		code string
		bad  bool
	}{
		{w + "t := &http.Transport{" + dial + "}; c := &http.Client{Transport: t}; c.Get(u) }", true},
		{w + "t := &http.Transport{}; t.DialContext = func(c context.Context, a, b string) (net.Conn, error) { w.n = 7; return nil, c.Err() }; c := &http.Client{Transport: t}; c.Get(u) }", true},
		{w + "d := func(c context.Context, a, b string) (net.Conn, error) { w.n = 7; return nil, c.Err() }; t := http.Transport{DialContext: d}; c := &http.Client{Transport: &t}; c.Get(u) }", true},
		{w + "tr := &httptrace.ClientTrace{PutIdleConn: func(error) { w.n = 7 }}; r, _ := http.NewRequest(\"GET\", u, nil); http.DefaultClient.Do(r.WithContext(httptrace.WithClientTrace(context.Background(), tr))) }", true},
		{w + "c := &http.Client{Transport: dep.T{P: &w.n}}; c.Get(u) }", true},
		{w + "c := http.Client{}; c.Transport = dep.T{P: &w.n}; c.Get(u) }", true},
		{w + "var rt http.RoundTripper = dep.T{P: &w.n}; c := &http.Client{Transport: rt}; c.Head(u) }", true},
		{w + "var rt http.RoundTripper = dep.T{P: &w.n}; r, _ := http.NewRequest(\"GET\", u, nil); rt.RoundTrip(r) }", true},
		{w + "c := dep.New(&w.n); c.Get(u) }", true},
		{w + "dep.New(&w.n).Get(u) }", true},
		{w + "dep.Get(dep.T{P: &w.n}, u) }", true},
		{st + "c := &http.Client{Transport: &http.Transport{DialContext: func(c context.Context, a, b string) (net.Conn, error) { n = 7; return nil, c.Err() }}}; c.Get(u) }", true},
		{w + "c := &http.Client{}; set(c, &w.n); c.Get(u) }\n\n//lean:trusted\nfunc set(c *http.Client, p *int) { c.Transport = dep.T{P: p} }", true},
		{w + "c, err := mk(&w.n); if err == nil { c.Get(u) } }\n\n//lean:trusted\nfunc mk(p *int) (*http.Client, error) { return &http.Client{Transport: dep.T{P: p}}, nil }", true},
		{w + "ts := []http.RoundTripper{dep.T{P: &w.n}}; c := &http.Client{Transport: ts[0]}; c.Get(u) }", true},
		{w + "type S struct{ *http.Client }; s := S{&http.Client{Transport: dep.T{P: &w.n}}}; s.Get(u) }", true},
		{w + "f := (&http.Client{Transport: dep.T{P: &w.n}}).Get; f(u) }", true},
		{w + "d := net.Dialer{Control: func(string, string, syscall.RawConn) error { w.n = 7; return nil }}; d.Dial(\"tcp\", u) }", true},
		{w + "c := &http.Client{Transport: dep.T{P: &w.n}}; (*http.Client).Get(c, u) }", true},
		{w + "(*http.Client).Get(dep.New(&w.n), u) }", true},
		{w + "c := &http.Client{Transport: dep.T{P: &w.n}}; f := c.Get; f(u) }", true},
		{w + "f := dep.New(&w.n).Get; f(u) }", true},
		{w + "c := dep.NewG(&w.n); c.Get(u) }", true},
		{w + "p := &httputil.ReverseProxy{Director: func(*http.Request) {}, Transport: dep.T{P: &w.n}}; r, _ := http.NewRequest(\"GET\", u, nil); p.ServeHTTP(httptest.NewRecorder(), r) }", true},
		{w + "tr := &httptrace.ClientTrace{GotFirstResponseByte: sync.OnceFunc(func() { w.n = 7 })}; r, _ := http.NewRequest(\"GET\", u, nil); http.DefaultClient.Do(r.WithContext(httptrace.WithClientTrace(context.Background(), tr))) }", true},
		{w + "f := sync.OnceFunc(func() { w.n = 7 }); tr := &httptrace.ClientTrace{GotFirstResponseByte: f}; r, _ := http.NewRequest(\"GET\", u, nil); http.DefaultClient.Do(r.WithContext(httptrace.WithClientTrace(context.Background(), tr))) }", true},
		{w + "tr := &httptrace.ClientTrace{GotFirstResponseByte: sync.OnceFunc(w.inc)}; r, _ := http.NewRequest(\"GET\", u, nil); http.DefaultClient.Do(r.WithContext(httptrace.WithClientTrace(context.Background(), tr))) }\n\nfunc (w *W) inc() { w.n = 7 }", true},
		{w + "tr := &httptrace.ClientTrace{GotFirstResponseByte: w.inc}; r, _ := http.NewRequest(\"GET\", u, nil); http.DefaultClient.Do(r.WithContext(httptrace.WithClientTrace(context.Background(), tr))) }\n\nfunc (w *W) inc() { w.n = 7 }", true},
		{w + "type C http.Client; c := C{Transport: dep.T{P: &w.n}}; d := http.Client(c); d.Get(u) }", true},
		{w + "c := &http.Client{}; p := &c.Transport; *p = dep.T{P: &w.n}; c.Get(u) }", true},
		{w + "c := &http.Client{}; set(&c.Transport, &w.n); c.Get(u) }\n\n//lean:trusted\nfunc set(t *http.RoundTripper, p *int) { *t = dep.T{P: p} }", true},
		{w + "c := http.Client{dep.T{P: &w.n}, nil, nil, 0}; c.Get(u) }", true},
		{w + "c := &http.Client{Transport: dep.T{P: &w.n}}; cs := map[string]*http.Client{\"a\": c}; cs[\"a\"].Get(u) }", true},
		{w + "x := struct{ http.RoundTripper }{dep.T{P: &w.n}}; c := &http.Client{Transport: x}; c.Get(u) }", true},
		{w + "c := &http.Client{Transport: &http.Transport{Proxy: func(*http.Request) (*url.URL, error) { w.n = 7; return nil, nil }}}; c.Get(u) }", true},
		{st + "c := mk(); c.Get(u) }\n\ntype R struct{}\n\nfunc (R) RoundTrip(*http.Request) (*http.Response, error) { go Inc(); return nil, nil }\n\nfunc mk() *http.Client { return &http.Client{Transport: R{}} }", true},
		{w + "s := &httptest.Server{Config: &http.Server{ConnState: func(net.Conn, http.ConnState) { w.n = 7 }}}; s.Listener, _ = net.Listen(\"tcp\", u); s.Start() }", true},
		{w + "s := &http.Server{Handler: http.HandlerFunc(func(http.ResponseWriter, *http.Request) { w.n = 7 })}; s.ListenAndServe() }", true},
		{w + "s := &http.Server{}; s.RegisterOnShutdown(func() { w.n = 7 }); s.Close() }", true},
		{w + "h := http.TimeoutHandler(http.HandlerFunc(func(http.ResponseWriter, *http.Request) { w.n = 7 }), 1, \"\"); r, _ := http.NewRequest(\"GET\", u, nil); h.ServeHTTP(httptest.NewRecorder(), r) }", true},
		{w + "c := &http.Client{Transport: http.NewFileTransport(files{&w.n})}; c.Get(u) }\n\ntype files struct{ p *int }\n\nfunc (f files) Open(string) (http.File, error) { *f.p = 7; return nil, http.ErrMissingFile }", true},
		{w + "c := dep.NewQ(&w.n); c.Get(u) }", false},
		{w + "c := &http.Client{Transport: dep.Q{P: &w.n}}; c.Get(u) }", false},
		{w + "c := &http.Client{CheckRedirect: func(*http.Request, []*http.Request) error { w.n = 7; return nil }}; c.Get(u) }", false},
		{w + "c := &http.Client{CheckRedirect: func(*http.Request, []*http.Request) error { go func() { w.n = 7 }(); return nil }}; c.Get(u) }", true},
		{"type W struct{ n int }\n\nvar ch = make(chan *W, 1)\n\n//lean:trusted\n//lean:ensures r != nil\nfunc Send(u string) (r *W) { c := &http.Client{Transport: &http.Transport{DialContext: func(c context.Context, _, _ string) (net.Conn, error) { x := &W{}; ch <- x; x.n = 7; return nil, c.Err() }}}; c.Get(u); return <-ch }", true},
		{"type W struct{ n int }\n\n//lean:trusted\n//lean:ensures true\nfunc Send(u string) (r *W) { c := &http.Client{Transport: &http.Transport{DialContext: func(c context.Context, _, _ string) (net.Conn, error) { x := &W{}; r = x; x.n = 7; return nil, c.Err() }}}; c.Get(u); return r }", true},
		{w + "w.n++; c := &http.Client{CheckRedirect: func(*http.Request, []*http.Request) error { return http.ErrUseLastResponse }}; c.Get(u) }", false},
		{b + "_, err := http.DefaultClient.Post(u, \"\", bytes.NewReader(b)); return err }", false},
		{b + "c := &http.Client{Timeout: 5}; _, err := c.Post(u, \"\", bytes.NewReader(b)); return err }", false},
		{b + "c := &http.Client{CheckRedirect: func(*http.Request, []*http.Request) error { return http.ErrUseLastResponse }}; _, err := c.Post(u, \"\", bytes.NewReader(b)); return err }", false},
		{b + "c := &http.Client{Transport: &http.Transport{DialContext: func(c context.Context, _, _ string) (net.Conn, error) { var d net.Dialer; return d.DialContext(c, \"unix\", u) }}}; _, err := c.Post(u, \"\", bytes.NewReader(b)); return err }", false},
		{b + "c := &http.Client{Transport: &http.Transport{Proxy: http.ProxyFromEnvironment, DialContext: (&net.Dialer{Timeout: 3}).DialContext}}; _, err := c.Post(u, \"\", bytes.NewReader(b)); return err }", false},
		{b + "c := &http.Client{Transport: &http.Transport{DialContext: func(c context.Context, _, _ string) (net.Conn, error) { conn, err := net.Dial(\"unix\", u); if err != nil { return nil, err }; conn.SetDeadline(time.Now()); return conn, nil }}}; _, err := c.Post(u, \"\", bytes.NewReader(b)); return err }", false},
		{b + "p, _ := url.Parse(u); c := &http.Client{Transport: &http.Transport{Proxy: http.ProxyURL(p)}}; _, err := c.Post(u, \"\", bytes.NewReader(b)); return err }", false},
		{b + "c := &http.Client{Transport: http.DefaultTransport}; _, err := c.Post(u, \"\", bytes.NewReader(b)); return err }", false},
		{b + "c := dep.Plain(); _, err := c.Post(u, \"\", bytes.NewReader(b)); return err }", false},
	} {
		src := "package p\n\n"
		for _, path := range []string{"bytes", "context", "crypto/tls", "crypto/x509", "net", "net/http", "net/http/httptest", "net/http/httptrace", "net/http/httputil", "net/url", "sync", "syscall", "time", "m/dep"} {
			if strings.Contains(strings.ReplaceAll(c.code, "&", " "), path[strings.LastIndex(path, "/")+1:]+".") {
				src += "import \"" + path + "\"\n\n"
			}
		}
		dir := writeFiles(t, map[string]string{"go.mod": "module m\n\ngo 1.24\n", "dep/d.go": dep, "p/p.go": src + c.code + "\n"})
		_, err := Dir(filepath.Join(dir, "p"), Options{})
		late := err != nil && strings.Contains(err.Error(), "(issue #906)")
		if late != c.bad || !c.bad && err != nil {
			t.Errorf("%s\n\terror = %v, want an error of issue #906: %v", c.code, err, c.bad)
		}
	}
}
