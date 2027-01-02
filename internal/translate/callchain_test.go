package translate

import (
	"os"
	"path/filepath"
	"testing"
	"time"
)

// A chain of 36 calls that give back their receiver takes about two seconds (issue #1973).
// It had no end when each call multiplied the number of equal parts of the value.
func TestCallChainEnds(t *testing.T) {
	src, err := os.ReadFile(filepath.Join("testdata", "callchain", "input.go"))
	if err != nil {
		t.Fatal(err)
	}
	done := make(chan bool, 1)
	go func() {
		// The errors are in the golden file.
		_, _ = Sources(map[string][]byte{"input.go": src}, Options{})
		done <- true
	}()
	select {
	case <-done:
	case <-time.After(time.Minute):
		t.Fatal("no answer after a minute")
	}
}
