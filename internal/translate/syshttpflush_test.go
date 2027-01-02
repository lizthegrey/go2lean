package translate

import (
	"net/http"
	"net/http/httptest"
	"testing"
)

// The model of w.(http.Flusher).Flush() assumes that the server's writer
// always has the method, and that a call of it returns: on a new response,
// after a write, after http.Error and twice in a row.
func TestHTTPServerWriterFlushes(t *testing.T) {
	for _, h2 := range []bool{false, true} {
		returned := make(chan bool, 1)
		s := httptest.NewUnstartedServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			defer func() { returned <- recover() == nil }()
			w.(http.Flusher).Flush()
			w.Write([]byte("x"))
			w.(http.Flusher).Flush()
			http.Error(w, "late", http.StatusInternalServerError)
			w.(http.Flusher).Flush()
			w.(http.Flusher).Flush()
		}))
		s.EnableHTTP2 = h2
		if h2 {
			s.StartTLS()
		} else {
			s.Start()
		}
		for _, method := range []string{http.MethodGet, http.MethodHead} {
			req, err := http.NewRequest(method, s.URL, nil)
			if err != nil {
				t.Fatal(err)
			}
			resp, err := s.Client().Do(req)
			if err != nil {
				t.Fatal(err)
			}
			resp.Body.Close()
			if want := map[bool]int{false: 1, true: 2}[h2]; resp.ProtoMajor != want {
				t.Errorf("HTTP/%d, want HTTP/%d", resp.ProtoMajor, want)
			}
			if !<-returned {
				t.Errorf("%s on HTTP/%d: Flush panicked", method, resp.ProtoMajor)
			}
		}
		s.Close()
	}
}
