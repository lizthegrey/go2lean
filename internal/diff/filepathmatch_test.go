package diff

import (
	"fmt"
	"path/filepath"
	"strings"
	"testing"
)

func TestFilepathMatch(t *testing.T) {
	if filepath.Separator != '/' {
		t.Skip("Unix paths only")
	}
	const cases = 40
	r, err := Run(filepath.Join("testdata", "FilepathMatch"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 3*cases || len(r.Skipped) != 0 || len(r.Unknown) != 0 || len(r.Mismatches) != 0 {
		t.Fatalf("%d calls, skipped %v, unknown %v, mismatches %v", r.Calls, r.Skipped, r.Unknown, r.Mismatches)
	}
}

// Include a malformed later chunk after a mismatch, a malformed current
// chunk, and star retries that start within a multibyte character.
func TestFilepathMatchBytes(t *testing.T) {
	if filepath.Separator != '/' {
		t.Skip("Unix paths only")
	}
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.FilepathMatch
open Go2Lean
def observe (p s : GoString) : Char :=
  match FilepathMatch.result p s with
  | (true, none) => 'Y'
  | (false, none) => 'N'
  | (false, some _) => 'E'
  | (true, some _) => '!'
def check (names : List GoString) (p : GoString) (want : String) : IO Unit := do
  let got := String.ofList (names.map (observe p))
  unless got == want do
    throw (IO.userError s!"pattern {repr p}: got {got}, want {want}")
`)
	src.WriteString("def main : IO Unit := do\n")
	patterns := []string{"", "*", "**a", "?", "*?", "*/?", "a*[", "a[", "[/]", "[^a-z]", "[a-z0-9]", "[z-a]", "[α-ω]", "[\\]]", "[\\-]", "[*]", "[]", "[a-]", "[\xff]", "[�]", "\\*", "\\", "\xff", "*\xa9", "a**b*c", "*/x/*.toml"}
	names := []string{"", "a", "aa", "abc", "abbbc", "0", "/", "a/b", "a/x/a.toml", "β", "é", "\xff", "�", "]", "-", "*", "\x00"}
	var args []string
	for _, s := range names {
		args = append(args, stringValue(s).leanLit)
	}
	fmt.Fprintf(&src, "  let names : List GoString := [%s]\n", strings.Join(args, ","))
	for _, p := range patterns {
		var want strings.Builder
		for _, s := range names {
			ok, err := filepath.Match(p, s)
			switch {
			case err != nil:
				want.WriteByte('E')
			case ok:
				want.WriteByte('Y')
			default:
				want.WriteByte('N')
			}
		}
		fmt.Fprintf(&src, "  check names %s %q\n", stringValue(p).leanLit, want.String())
	}
	if out, err := runLeanFile(lean, src.String(), true); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}
