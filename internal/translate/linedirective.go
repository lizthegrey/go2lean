package translate

import (
	"bytes"
	"go/scanner"
	"go/token"
)

// noLineDirectives gives src with no //line and /*line directives, each byte at its
// place: go/scanner takes a comment as one only if a space follows the word line,
// and here a tab does. The positions of the translator are then the real ones. With
// a directive, a file could take the name and the lines of another one, and
// an error would be in a declaration of the wrong file (issue #1496).
func noLineDirectives(src []byte) []byte {
	if !bytes.Contains(src, []byte("//line ")) && !bytes.Contains(src, []byte("/*line ")) {
		return src
	}
	out := bytes.Clone(src)
	f := token.NewFileSet().AddFile("", -1, len(src))
	var s scanner.Scanner
	s.Init(f, src, nil, scanner.ScanComments)
	for {
		pos, tok, _ := s.Scan()
		if tok == token.EOF {
			return out
		}
		// The text is of a comment: a string can have the same characters.
		if tok != token.COMMENT {
			continue
		}
		if at := f.Offset(pos) + len("//"); bytes.HasPrefix(src[at:], []byte("line ")) {
			out[at+len("line")] = '\t'
		}
	}
}
