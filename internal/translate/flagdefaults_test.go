package translate

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestFlagPrintDefaults(t *testing.T) {
	const use = `package p
import f "flag"
//lean:may_panic
func F() { f.PrintDefaults(); (f.PrintDefaults)() }
`
	res, err := Sources(map[string][]byte{"use.go": []byte(use)}, Options{})
	if err != nil {
		t.Fatal(err)
	}
	if strings.Count(res.Gen, "Std.flagPrintDefaults") != 2 || !strings.Contains(res.Gen, "GoIO Unit") {
		t.Fatal(res.Gen)
	}
	for name, hook := range map[string]string{
		"replace":        "b.CommandLine = nil",
		"writer":         "c:=b.CommandLine; c.SetOutput(nil)",
		"value":          `b.Var(v{}, "x", "")`,
		"function value": "_ = b.TextVar",
		"visit":          "b.Visit(func(f *b.Flag){f.Value=v{}})",
		"visit all":      "b.VisitAll(func(f *b.Flag){f.Value=v{}})",
		"lookup":         `b.Lookup("x").Value=v{}`,
	} {
		t.Run(name, func(t *testing.T) {
			src := `package p
import b "flag"
type v struct{}
func (v) String() string {panic("called")}
func (v) Set(string) error {return nil}
func setup(){` + hook + "}"
			_, err := Sources(map[string][]byte{"use.go": []byte(use), "setup.go": []byte(src)}, Options{})
			if err == nil || !strings.Contains(err.Error(), "flag.PrintDefaults when") {
				t.Fatalf("want PrintDefaults rejection, got %v", err)
			}
		})
	}
}

// A sibling dependency can register a value before the translated
// function runs, even if the translated package never imports it.
func TestFlagPrintDefaultsDependency(t *testing.T) {
	root := t.TempDir()
	for name, src := range map[string]string{
		"go.mod": "module example.org/m\n\ngo 1.24\nrequire example.org/ext v0.0.0\nreplace example.org/ext => ./ext\n",
		"main.go": `package main
import (_ "example.org/m/lib"; _ "example.org/ext")
func main(){}`,
		"lib/use.go": `package lib
import "flag"
//lean:may_panic
func Usage(){flag.PrintDefaults()}`,
		"ext/go.mod": "module example.org/ext\n\ngo 1.24\n",
		"ext/hook.go": `package ext
import . "flag"
type v struct{}
func (v) String() string {return ""}
func (v) Set(string) error {return nil}
func init(){Var(v{}, "v", "")}`,
	} {
		file := filepath.Join(root, name)
		if err := os.MkdirAll(filepath.Dir(file), 0755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(file, []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
	}
	_, err := Dir(filepath.Join(root, "lib"), Options{})
	if err == nil || !strings.Contains(err.Error(), "flag.PrintDefaults when") {
		t.Fatalf("want dependency rejection, got %v", err)
	}
}
