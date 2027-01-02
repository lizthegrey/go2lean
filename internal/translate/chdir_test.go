package translate

import (
	"strings"
	"testing"
)

func TestChdirInput(t *testing.T) {
	const src = `package p
import fs "os"
func Move(dir string) error {
	if err := fs.Chdir(dir); err != nil { return err }
	return fs.Chdir(dir)
}
`
	res, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
	if err != nil {
		t.Fatal(err)
	}
	if strings.Count(res.Gen, "Std.osChdir") != 2 || !strings.Contains(res.Gen, "GoIO") {
		t.Fatalf("expected two Chdir inputs in GoIO:\n%s", res.Gen)
	}

	// An init function cannot thread the world through either call.
	for _, call := range []string{`fs.Chdir(".")`, `Move(".")`} {
		_, err := Sources(map[string][]byte{"input.go": []byte(src + "func init() { _ = " + call + " }")}, Options{})
		if err == nil || !strings.Contains(err.Error(), "reads an input") {
			t.Errorf("init call %s: %v", call, err)
		}
	}

	// The pinned urfave/cli topRunAction returns a function literal.
	const action = `func Action() func() error {
		return func() error { return fs.Chdir(".") }
	}`
	_, err = Sources(map[string][]byte{"input.go": []byte(src + action)}, Options{})
	if err == nil || !strings.Contains(err.Error(), "in a function literal") {
		t.Errorf("Chdir in a returned function: %v", err)
	}
}
