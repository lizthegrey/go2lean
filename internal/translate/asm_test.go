package translate

import (
	"strings"
	"testing"
)

// TestAsmVars checks that a variable that an assembly file writes is an error. The
// instructions are for different processors, so the assembler skips them.
func TestAsmVars(t *testing.T) {
	const src = "package p\n\nvar v int\n\n//lean:trusted\nfunc bump()\n\n//lean:ensures result == 0\nfunc F() int { bump(); return v }\n"
	gen := func(files map[string]string) error {
		files["go.mod"], files["p.go"] = "module p\n\ngo 1.24\n", src
		_, err := Dir(writeFiles(t, files), Options{})
		return err
	}
	skip := func(s string) string { return "#ifdef go2lean_never\n" + s + "\n#endif\n" }
	for _, asm := range []string{
		"INCQ ·v(SB)",
		"MOVQ AX, ·v+0(SB)",
		"loop: INCQ ·v(SB)",
		"MOVD ·v(SB), R0; ADD $1, R0; MOVD R0, ·v(SB)",
		"STP (R0, R1), ·v(SB)",
		"XCHGQ ·v(SB), AX",
		"CMPXCHGQ CX, ·v(SB)",
		"MOVB $'\"', AX; INCQ ·v(SB) // \"",
		"/* MOVQ ·v(SB),\n AX */ INCQ ·v(SB)",
		"#define V ·v(SB)",
		"#define BUMP(r) MOVQ r, ·v(SB)",
		"BUMP(·v(SB), AX)",
	} {
		if err := gen(map[string]string{"p.s": skip(asm)}); err == nil || !strings.Contains(err.Error(), "the package-level variable v, which assembly can write (p.s:") {
			t.Errorf("%s: %v, want an error", asm, err)
		}
	}
	// Go gives v the value 5.
	if err := gen(map[string]string{"p.s": "DATA ·v+0(SB)/8, $5\nGLOBL ·v(SB), 16, $8\n"}); err == nil || !strings.Contains(err.Error(), "(p.s:1)") {
		t.Errorf("DATA: %v, want an error", err)
	}
	if err := gen(map[string]string{"p.s": "#include \"v.h\"\n", "v.h": "#define BUMP INCQ ·v(SB)\n"}); err == nil || !strings.Contains(err.Error(), "(v.h:1)") {
		t.Errorf("a header: %v, want an error", err)
	}
	if err := gen(map[string]string{"p.s": skip(`MOVQ ·v(SB), AX // MOVQ AX, ·v(SB)
	MOVD $·v+8(SB), R6;     \\
	LEAQ ·v(SB), R14
	CMPB ·v(SB), $1
	TESTB $1, ·v(SB)
	MOVQ AX, ·v<>(SB)
	/* INCQ ·v(SB) */
TEXT ·bump(SB), 4, $0-0`)}); err != nil {
		t.Errorf("assembly that only reads v: %v", err)
	}
}
