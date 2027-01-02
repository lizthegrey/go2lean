package translate

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestSystemPlaces: the places of a concurrent program are those of the file on the disk,
// also if go2lean gives the file a new text (#1963). run-diff puts its calls there, and a
// wrong body gives no error.
func TestSystemPlaces(t *testing.T) {
	dir := filepath.Join("..", "diff", "testdata", "lifted")
	res, err := Dir(dir, Options{})
	if err != nil {
		t.Fatal(err)
	}
	if len(res.SystemRuns) != 4 {
		t.Fatalf("got %d systems, want 4", len(res.SystemRuns))
	}
	src, err := os.ReadFile(filepath.Join(dir, "input.go"))
	if err != nil {
		t.Fatal(err)
	}
	text := string(src)
	for _, run := range res.SystemRuns {
		for i, b := range run.Bodies {
			if text[b.From] != '{' || text[b.To] != '}' {
				t.Errorf("%s: the body %d is %q", run.Name, i, text[b.From:b.To+1])
			}
		}
		main := run.Bodies[0]
		if want := "func " + run.Name + "() "; !strings.HasSuffix(text[:main.From], want) {
			t.Errorf("%s: the first body is not that of %s", run.Name, want)
		}
		for i, e := range run.Ends {
			last := i == len(run.Ends)-1
			if last && e.Offset != main.To || !last && !strings.HasPrefix(text[e.Offset:], "return") {
				t.Errorf("%s: the end %d is at %q", run.Name, i, text[e.Offset:main.To+1])
			}
		}
	}
}
