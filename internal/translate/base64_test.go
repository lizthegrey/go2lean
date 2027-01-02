package translate

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestBase64Calls(t *testing.T) {
	const header = "package p\nimport b \"encoding/base64\"\n"
	src := header + `
func Text(src []byte) string { return b.StdEncoding.EncodeToString(src) }
func Read(s string) ([]byte,error) { return b.StdEncoding.DecodeString(s) }
func Size(n int) int { return b.StdEncoding.EncodedLen(n) }
func Write(dst []byte, s string) { b.StdEncoding.Encode(dst, []byte(s)) }
`
	res, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
	if err != nil {
		t.Fatal(err)
	}

	for _, name := range []string{"EncodeToString", "DecodeString", "EncodedLen", "Encode "} {
		if !strings.Contains(res.Gen, "Std.base64"+name) {
			t.Errorf("missing %s in %s", name, res.Gen)
		}
	}
	for name, body := range map[string]string{
		"url":        "return b.URLEncoding.EncodeToString(nil)",
		"raw":        "return b.RawStdEncoding.EncodeToString(nil)",
		"nil":        "var e *b.Encoding; return e.EncodeToString(nil)",
		"alias":      "e:=b.StdEncoding;return e.EncodeToString(nil)",
		"method":     "f:=b.StdEncoding.EncodeToString;return f(nil)",
		"expression": "return (*b.Encoding).EncodeToString(b.StdEncoding,nil)",
		"promoted":   "type E struct{*b.Encoding};return E{}.EncodeToString(nil)",
		"overlap":    "s:=make([]byte,12);b.StdEncoding.Encode(s,s[:6]);return string(s)",
		"replace":    "b.StdEncoding=b.URLEncoding;return b.StdEncoding.EncodeToString(nil)",
		"overwrite":  "*b.StdEncoding=*b.URLEncoding;return b.StdEncoding.EncodeToString(nil)",
		"escape":     "_ = &b.StdEncoding;return b.StdEncoding.EncodeToString(nil)",
	} {
		t.Run(name, func(t *testing.T) {
			_, err := Sources(map[string][]byte{"p.go": []byte(header + "func F() string {" + body + "}")}, Options{})
			if err == nil || !strings.Contains(err.Error(), "encoding/base64") {
				t.Fatalf("want base64 rejection, got %v", err)
			}
		})
	}
}

func TestBase64ImporterWrite(t *testing.T) {
	for _, external := range []bool{false, true} {
		root := t.TempDir()
		main := `package main
import (_ "example.org/m/lib"; enc "encoding/base64")
func init(){*enc.StdEncoding=*enc.URLEncoding}
func main(){}`
		if external {
			main = `package main
import (_ "example.org/m/lib"; _ "example.org/other")
func main(){}`
		}
		for path, src := range map[string]string{
			"go.mod": "module example.org/m\n\ngo 1.24\nrequire example.org/other v0.0.0\nreplace example.org/other => ./other\n",
			"lib/lib.go": `package lib
import . "encoding/base64"
func F(s string) ([]byte,error) {return StdEncoding.DecodeString(s)}`,
			"main.go":      main,
			"other/go.mod": "module example.org/other\n\ngo 1.24\n",
			"other/other.go": `package other
import b "encoding/base64"
func init(){b.StdEncoding=b.RawStdEncoding}`,
		} {
			file := filepath.Join(root, path)
			if err := os.MkdirAll(filepath.Dir(file), 0755); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(file, []byte(src), 0600); err != nil {
				t.Fatal(err)
			}
		}
		_, err := Dir(filepath.Join(root, "lib"), Options{})
		if err == nil || !strings.Contains(err.Error(), "StdEncoding may be changed") {
			t.Fatalf("external=%v: want importer rejection, got %v", external, err)
		}
	}
}
