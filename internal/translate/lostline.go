package translate

import (
	"go/token"
	"regexp"
	"slices"
	"strings"
)

// go2lean reads a comment only if it starts with //lean: and a directive, and
// of a condition it reads one line, up to a comment in it. What is lost in
// another way says more than the model has: with `// lean:requires i < len(b)`
// on a //lean:trusted function, no caller has to show the condition (#1315).

// lostDirectiveRE is a line with a typo before the name of a directive:
// " lean:requires", "Lean:requires", "lean requires", "lean.requires". Lean with a
// capital can also be the language in a text: "Lean reads the name", "Lean. Heap".
var lostDirectiveRE = regexp.MustCompile(`^\s*[/*+@#!:.]?\s*(?:lean(?:\s+|\s*[^\w\s/]\s*|_)|(?i:lean)(?:\s*:\s*|\s*[^\w\s/]|_))` +
	`((?i:requires|ensures|invariant|decreases|on[\s_-]?panic|may[\s_-]?panic|may[\s_-]?block|trusted|weak|` +
	`always|terminates|system|heap|def|import|reads|slice|same[\s_-]?pointers|callee))\b`)

// condKinds are the directives whose text is a Go expression.
var condKinds = map[string]bool{"requires": true, "ensures": true, "on_panic": true, "invariant": true, "decreases": true, "always": true}

// checkLostLines reports the comments that look like a contract, or a part of
// one, and that go2lean does not read. The comment of the package is text.
func (t *translator) checkLostLines() {
	// A rewrite can move a line or make copies of it (closurearg.go), so the lines of the
	// package are those of written. Each other line is one of another package (copynodes.go).
	own := map[string]bool{}
	for _, f := range t.written {
		own[t.fset.Position(f.Pos()).Filename] = true
	}
	moved := false
	report := func(pos token.Pos, msg string) {
		if !moved || !own[t.fset.Position(pos).Filename] {
			t.errorf(pos, "%s", msg)
		}
	}
	for i, f := range slices.Concat(t.written, t.files) {
		moved = i >= len(t.written)
		if t.fset.Position(f.Pos()).Filename == builtinsFile {
			continue
		}
		for _, g := range f.Comments {
			if g.Pos() < f.Package {
				continue
			}
			contract := hasDirective(g)
			for _, c := range g.List {
				if kind, text, ok := cutDirective(c); ok {
					if kind == "callee" {
						kind, text, _ = strings.Cut(strings.TrimSpace(text), " ")
					}
					if condKinds[kind] && (indexOutsideLiterals(text, "//") >= 0 || indexOutsideLiterals(text, "/*") >= 0) {
						report(c.Pos(), "a comment in the condition of //lean:"+kind+": go2lean would not read what is in it. Put the comment on a line of its own")
					}
					continue
				}
				at := c.Pos()
				for line := range strings.SplitAfterSeq(c.Text, "\n") {
					n := token.Pos(len(line))
					if at == c.Pos() {
						line = line[2:]
					}
					if m := lostDirectiveRE.FindStringSubmatch(line); m != nil {
						report(at, "go2lean does not read this line: a directive starts with //lean: and its name, with no space and no capital. Write //lean:"+directiveName(m[1])+", or put another word first if the line is text")
					} else if contract && startsWithOperator(line) {
						report(at, "go2lean does not read this line as a part of the contract: a condition is on one line. Put it at the end of the condition, or in a //lean: line of its own")
					}
					at += n
				}
			}
		}
	}
}

// directiveName gives the name of the directive in a match of lostDirectiveRE.
func directiveName(s string) string {
	return strings.NewReplacer(" ", "_", "-", "_", "\t", "_").Replace(strings.ToLower(s))
}

// startsWithOperator tells if a line of a comment continues a condition.
func startsWithOperator(line string) bool {
	line = strings.TrimLeft(line, " \t")
	return strings.HasPrefix(line, "&&") || strings.HasPrefix(line, "||") || strings.HasPrefix(line, "==>")
}
