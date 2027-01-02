package diff

import (
	"bytes"
	"encoding/base64"
	"fmt"
	"math"
	"math/rand"
	"path/filepath"
	"strings"
	"testing"
)

func TestBase64(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.Base64
open Go2Lean

def read64 (s : GoString) : IO Unit := do
  match Std.base64DecodeString s with
  | .ok (b, none) => IO.println s!"{b.data.toList} ok"
  | .ok (b, some (.val "encoding/base64.CorruptInputError" false [.int64 i] [] msg none)) =>
    IO.println s!"{b.data.toList} {i} {msg.data.toList}"
  | _ => throw (IO.userError "unexpected decode result")

def write64 (b dst : Slice UInt8) : IO Unit := do
  match Std.base64EncodeToString b, Std.base64Encode dst b with
  | .ok s, .ok d => IO.println s!"{s.data.toList} {d.data.toList}"
  | .ok _, .error (.panic _) => IO.println "short"
  | _, _ => throw (IO.userError "unexpected encode result")

def size64 (n : GoInt) : IO Unit := do
  match Std.base64EncodedLen n with
  | .ok v => IO.println v
  | _ => throw (IO.userError "unexpected length failure")

def main : IO Unit := do
`)
	enc := base64.StdEncoding
	var want []string
	read := func(s string) {
		fmt.Fprintf(&src, "  read64 (GoString.ofList %s)\n", binaryLiteral([]byte(s)))
		b, err := enc.DecodeString(s)
		line := binaryLiteral(b)
		if err == nil {
			line += " ok"
		} else {
			line += fmt.Sprintf(" %d %s", err.(base64.CorruptInputError), binaryLiteral([]byte(err.Error())))
		}
		want = append(want, line)
	}
	for _, s := range []string{"", "\r\n", "/", "A\r\n", "AA", "AAA", "A=", "==", "AA=\n", "AB=\r\n?", "AB=\n=", "AA==\r\nX", "AB==", "AAB=", "AA=A", "ABCD\nA/==!", "AAAA/\xff", "AAAA\nAAAA\r\n\rA", "A A=", "----", "____", "//+/", "aGk=\n", "aGk=="} {
		read(s)
	}
	rng := rand.New(rand.NewSource(1475))
	for n := 0; n <= 24; n++ {
		b := make([]byte, n)
		rng.Read(b)
		text := enc.EncodeToString(b)
		read(text)
		if n > 0 {
			i := rng.Intn(len(text))
			read(text[:i] + "!" + text[i+1:])
		}
		dst := bytes.Repeat([]byte{255}, len(text)+n%3)
		fmt.Fprintf(&src, "  write64 (Slice.ofList %s) (Slice.ofList %s)\n", binaryLiteral(b), binaryLiteral(dst))
		enc.Encode(dst, b)
		want = append(want, binaryLiteral([]byte(text))+" "+binaryLiteral(dst))
	}
	src.WriteString("  write64 (Slice.ofList [1]) (Slice.ofList [0,0,0])\n")
	want = append(want, "short")
	for _, n := range []int{math.MinInt, -7, -1, 0, 1, 2, 3, 4, math.MaxInt - 2, math.MaxInt} {
		fmt.Fprintf(&src, "  size64 (%d)\n", n)
		want = append(want, fmt.Sprint(enc.EncodedLen(n)))
	}
	out, err := runLeanFile(lean, src.String(), true)
	if err != nil {
		t.Fatal(err)
	}
	got := strings.Split(strings.TrimSpace(out), "\n")
	if len(got) != len(want) {
		t.Fatalf("got %d lines, want %d: %s", len(got), len(want), out)
	}
	for i, w := range want {
		if got[i] != w {
			t.Errorf("case %d: Lean %s, Go %s", i, got[i], w)
		}
	}
}
