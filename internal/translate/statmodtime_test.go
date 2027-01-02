package translate

import (
	"strings"
	"testing"
)

func TestStatModTime(t *testing.T) {
	const header = "package p\nimport fs \"os\"\n"
	for _, src := range []string{
		"func F(p string) int64 {fi, err:=fs.Stat(p); if err!=nil{return 0};return fi.ModTime().UnixNano()}",
		"func F(p string) bool {fi,_:=fs.Stat(p);return fi.ModTime().Equal(fi.ModTime())}",
		"func F() int64 {fi,_:=fs.Stat(\"f\");return fi.Size()+fi.ModTime().Unix()}",
	} {
		r, err := Sources(map[string][]byte{"p.go": []byte(header + src)}, Options{})
		if err != nil {
			t.Errorf("%s: %v", src, err)
			continue
		}
		if !strings.Contains(r.Gen, "Std.fileInfoModTime") || strings.Count(r.Gen, "Std.osStat ") != 1 {
			t.Error(r.Gen)
		}
	}
	for _, src := range []string{
		"func F(fi fs.FileInfo){fi.ModTime()}",
		"func F(other fs.FileInfo){fi,_:=fs.Stat(\"f\");fi=other;fi.ModTime()}",
		"func F(){fi,_:=fs.Stat(\"f\"); x:=fi;x.ModTime()}",
		"func F(){fi,_:=fs.Stat(\"f\"); _=&fi;fi.ModTime()}",
		"func F(){fi,_:=fs.Stat(\"f\"); f:=fi.ModTime;f()}",
		"func F(){fi,_:=fs.Stat(\"f\"); fs.FileInfo.ModTime(fi)}",
		"func F(){fi,_:=fs.Stat(\"f\"); f:=func(){fi.ModTime()};f()}",
		"func F(){fi,_:=fs.Lstat(\"f\");fi.ModTime()}",
	} {
		if _, err := Sources(map[string][]byte{"p.go": []byte(header + src)}, Options{}); err == nil {
			t.Errorf("accepted %s", src)
		}
	}
}

// In Go, registering a deferred nil interface call panics even when an
// os.Exit would prevent the deferred action from running (#1838).
func TestDeferredFileInfo(t *testing.T) {
	for _, method := range []string{"Name", "Size", "IsDir", "ModTime"} {
		src := `package p
import "os"
func F(){f,_:=os.Stat(""); defer f.` + method + `(); os.Exit(7)}`
		_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
		if err == nil || !strings.Contains(err.Error(), "defer of a FileInfo method") {
			t.Errorf("%s: expected registration rejection, got %v", method, err)
		}
	}
}
