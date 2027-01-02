// Package trustedsamestd has trusted functions that use functions of the library which can give
// another result for the same arguments, in packages where most of them do not (issue #1938).
package trustedsamestd

import (
	"bufio"
	"context"
	"crypto/aes"
	"crypto/cipher"
	"fmt"
	"go/ast"
	"go/token"
	html "html/template"
	"net/textproto"
	"strings"
	"text/template"
	"time"
)

// Nonce starts with a random number.
//
//lean:trusted
//lean:ensures true
func Nonce() int {
	b, _ := aes.NewCipher(make([]byte, 16))
	a, _ := cipher.NewGCMWithRandomNonce(b)
	return int(a.Seal(nil, nil, []byte("abc"), nil)[0])
}

// Left has the time that is left in its text.
//
//lean:trusted
//lean:ensures true
func Left() string {
	c, stop := context.WithTimeout(context.Background(), time.Hour)
	defer stop()
	return c.(fmt.Stringer).String()
}

// Names has the order of a map.
//
//lean:trusted
//lean:ensures true
func Names(s string) string { return template.Must(template.New("a").Parse(s)).DefinedTemplates() }

//lean:trusted
//lean:ensures true
func HTML(s string) string { return html.Must(html.New("a").Parse(s)).Templates()[0].Name() }

//lean:trusted
//lean:ensures true
func Scope(a, b string) string {
	s := ast.NewScope(nil)
	s.Insert(ast.NewObj(ast.Var, a))
	s.Insert(ast.NewObj(ast.Var, b))
	return s.String()
}

//lean:trusted
//lean:ensures true
func Walk(a, b string) (n string) {
	f := map[string]*ast.File{a: {Name: ast.NewIdent(a)}, b: {Name: ast.NewIdent(b)}}
	ast.Inspect(&ast.Package{Files: f}, func(x ast.Node) bool {
		if id, ok := x.(*ast.Ident); ok {
			n += id.Name
		}
		return true
	})
	return n
}

//lean:trusted
//lean:ensures true
func Dial(a string) bool { _, err := textproto.Dial("tcp", a); return err == nil }

// Funcs panics at the first bad name that it finds in the map.
//
//lean:trusted
//lean:ensures true
func Funcs(a, b string) (s string) {
	defer func() { s = recover().(error).Error() }()
	template.New("a").Funcs(template.FuncMap{a: nil, b: nil})
	return ""
}

// Escaped has an address in its text.
//
//lean:trusted
//lean:ensures true
func Escaped() string { return template.HTMLEscaper(struct{ p *int }{new(int)}) }

//lean:trusted
//lean:ensures true
func Line() string {
	var b strings.Builder
	w := bufio.NewWriter(&b)
	_ = textproto.NewWriter(w).PrintfLine("%v", struct{ p *int }{new(int)})
	return b.String()
}

// These give the same result each time.
//
//lean:trusted
//lean:ensures true
func GCM() int {
	b, _ := aes.NewCipher(make([]byte, 16))
	a, _ := cipher.NewGCM(b)
	return int(a.Seal(nil, make([]byte, 12), []byte("abc"), nil)[0])
}

//lean:trusted
//lean:ensures true
func Parses(s string) bool { _, err := template.New("a").Parse(s); return err == nil }

//lean:trusted
//lean:ensures true
func Exported(s string) bool { return ast.IsExported(s) && token.IsIdentifier(s) }
