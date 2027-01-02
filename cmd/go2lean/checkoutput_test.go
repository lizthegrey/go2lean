package main

import (
	"bytes"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
)

// The caller of check can give one writer for the output and for the errors,
// as most tests here do. check loses no line when lake writes to both at one
// time (issue #1501). The lake of this test is a shell script.
// It writes less than 32 KB to each stream, the size of one read of os/exec, so that no
// line comes in two parts.
func TestCheckOneWriter(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("the lake of this test is a shell script")
	}
	bin := t.TempDir()
	script := `#!/bin/sh
(i=0; while [ $i -lt 2000 ]; do echo "out $i"; i=$((i+1)); done) &
(i=0; while [ $i -lt 2000 ]; do echo "err $i" >&2; i=$((i+1)); done) &
wait
`
	if err := os.WriteFile(filepath.Join(bin, "lake"), []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	t.Setenv("PATH", bin+string(os.PathListSeparator)+os.Getenv("PATH"))
	p := &project{dir: t.TempDir()}
	var out bytes.Buffer
	if err := p.check(nil, &out, &out); err != nil {
		t.Fatal(err)
	}
	// check runs lake two times: the build, and the axiom check.
	got := map[string]int{}
	for _, l := range strings.Split(strings.TrimSuffix(out.String(), "\n"), "\n") {
		got[l[:min(len(l), 4)]]++
	}
	if len(got) != 2 || got["out "] != 4000 || got["err "] != 4000 {
		t.Errorf("the lines of the output by their start = %q, want 4000 of each of \"out \" and \"err \"", got)
	}
}

// check says one time that it builds the library, in place of a line for each module
// of it (issue #1593). Each other line stays: a warning in the library, and all that
// lake says about the project, also with a name that is like that of the library.
func TestCheckLibraryProgress(t *testing.T) {
	in := []string{
		"info: go2lean: cloning https://github.com/kitproj/go2lean\n",
		"✔ [2/186] Built Go2Lean.GoInt (1.2s)\n",
		"✔ [3/186] Built Go2Lean.Gen.Strings:c.o\n",
		"⚠ [4/186] Built Go2Lean.Str (560ms)\n",
		"warning: Go2Lean/Str.lean:171:5: Variable name `h` is not explicitly referenced.\n",
		"✔ [5/186] Replayed Go2Lean.Map\n",
		"✖ [6/186] Building Go2Lean.Bytes (1s)\n",
		"error: Go2Lean/Bytes.lean:1:0: x\n",
		"✔ [7/186] Built Go2Lean (1.0s)\n",
		"✔ [8/186] Built abs.abs_gen (1s)\n",
		"✔ [9/186] Built Go2LeanUser.abs_gen (1s)\n",
		"⚠ [10/186] Built abs.abs_proofs (1s)\n",
		"warning: abs/abs_proofs.lean:15:2: declaration uses `sorry`\n",
		"✔ [11/186] Built Go2Lean.Last and more\n",
		"the end with no newline",
	}
	want := in[0] + "Building the Lean library of go2lean. This happens once for each version, and takes a minute or more.\n" +
		strings.Join(slices.Concat(in[3:5], in[6:8], in[9:]), "")
	for _, size := range []int{1, 7, 1 << 20} { // a line can come in parts
		var out bytes.Buffer
		p := &libraryProgress{w: &out}
		for b := []byte(strings.Join(in, "")); len(b) > 0; {
			n := min(size, len(b))
			if m, err := p.Write(b[:n]); m != n || err != nil {
				t.Fatalf("Write = %d, %v", m, err)
			}
			b = b[n:]
		}
		p.flush()
		if out.String() != want {
			t.Errorf("in parts of %d bytes:\n%s\nwant\n%s", size, out.String(), want)
		}
	}
}
