package diff

import (
	"bytes"
	"io"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

type stoppingWriter struct{}

func (stoppingWriter) Write([]byte) (int, error)       { panic("Write") }
func (stoppingWriter) WriteString(string) (int, error) { panic("WriteString") }

// The specializations of io.Copy must see the same writer call as WriteTo.
// Even a nil writer is safe when the source has no unread bytes (#1158).
func TestWriteToPanics(t *testing.T) {
	type source interface {
		io.Reader
		io.WriterTo
	}
	for _, tc := range []struct {
		name      string
		newReader func(string) source
		method    string
	}{
		{"buffer", func(s string) source { return bytes.NewBufferString(s) }, "Write"},
		{"bytes", func(s string) source { return bytes.NewReader([]byte(s)) }, "Write"},
		{"strings", func(s string) source { return strings.NewReader(s) }, "WriteString"},
	} {
		for _, op := range []string{"WriteTo", "Copy"} {
			for _, w := range []io.Writer{nil, stoppingWriter{}} {
				t.Run(tc.name+"/"+op, func(t *testing.T) {
					call := func(s string) (int64, error) {
						r := tc.newReader(s)
						if op == "Copy" {
							return io.Copy(w, r)
						}
						return r.WriteTo(w)
					}
					if n, err := call(""); n != 0 || err != nil {
						t.Fatalf("empty source returned %d, %v", n, err)
					}
					defer func() {
						if p := recover(); p == nil || (w != nil && p != tc.method) {
							t.Fatalf("writer %T: unexpected panic value %v", w, p)
						}
					}()
					call("x")
				})
			}
		}
	}
}

// The compiled placeholder never panics. Supply the writer's outcome as
// a hypothesis to check propagation and the tick on a normal return.
func TestWriteToResults(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	const proof = `import Go2Lean.State
open Go2Lean Go2Lean.Std

example (w : Writer) (s : World) (e : GoError) (h : writerStop s.tick w = some e)
    (b : Buffer) (hb : b.data.size ≠ 0) (r : StrReader) (hr : r.data.size ≠ 0) :
    (bufferWriteTo b w).run s = .error e ∧
    (strReaderWriteTo r w).run s = .error e := by
  rw [bufferWriteTo_run, ite_eq_right hb, h]
  refine ⟨rfl, ?_⟩
  have hf : World.fresh s = .ok (s.tick, { tick := s.tick + 1 }) := rfl
  simp only [strReaderWriteTo, hr, ↓reduceIte, StateT.run, bind, StateT.bind, Except.bind, hf, h]
  rfl

example (w : Writer) (s : World) (b : Buffer) (hb : b.data.size = 0)
    (r : StrReader) (hr : r.data.size = 0) :
    (bufferWriteTo b w).run s = .ok ((0, none, {}), s) ∧
    (strReaderWriteTo r w).run s = .ok ((0, none, {r with prevRune := -1}), s) := by
  rw [bufferWriteTo_run, ite_eq_left hb, strReaderWriteTo_empty r w s hr]
  exact ⟨rfl, rfl⟩

example (w : Writer) (hs : writerStop 4 w = none)
    (hc : writerCount 4 w 2 = 1) (e : Option Err) (he : writerError 4 w = e) (asBytes : Bool) :
    (bufferWriteTo {data := Slice.ofList [97,98]} w).run {tick := 4} =
        .ok ((1, (e <|> Io.errShortWrite), {data := Slice.ofList [98], back := #[97]}), {tick := 5}) ∧
    (strReaderWriteTo {data := Slice.ofList [97,98], size := 2, isBytes := asBytes} w).run {tick := 4} =
        .ok ((1, (e <|> Io.errShortWrite),
          {data := Slice.ofList [98], back := #[97], size := 2, isBytes := asBytes}), {tick := 5}) := by
  have hf : World.fresh {tick := 4} = .ok (4, {tick := 5}) := rfl
  have hn : (Slice.ofList [97,98] : Slice UInt8).size = 2 := rfl
  cases e
  all_goals simp only [bufferWriteTo, strReaderWriteTo, hn, hs, hc, he, StateT.run, bind,
    StateT.bind, Except.bind, hf, ↓reduceIte, Nat.reduceEqDiff]
  all_goals exact ⟨rfl, rfl⟩
`
	if out, err := runLeanFile(lean, proof, false); err != nil {
		t.Fatalf("WriteTo results: %v\n%s", err, out)
	}
}

// The examples prove their return values with //lean:may_panic. Dropping
// that allowance must fail both for WriteTo and for the reader's io.Copy.
func TestWriteToNeedsMayPanic(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	res, err := translate.Dir(filepath.Join("..", "..", "examples", "readers"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	src := res.Gen + "\nnamespace " + res.Namespace + `
example (w : Writer) (s : GoString) :
    ⦃ fun _ => True ⦄ Flush w s ⦃ fun _ _ => True ⦄ := by
  go_verify [Flush]

example (w : Writer) (s : GoString) :
    ⦃ fun _ => True ⦄ Window w s 0 0 s ⦃ fun _ _ => True ⦄ := by
  go_verify [Window]
` + "\nend " + res.Namespace + "\n"
	out, err := runLeanFile(lean, src, false)
	if err == nil || strings.Count(out, "go_verify could not prove this condition") != 2 {
		t.Fatalf("expected two failed no-panic proofs, got %v\n%s", err, out)
	}
}
