package translate

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"regexp"
	"strconv"
	"strings"
)

// regexpReads are the methods of *regexp.Regexp that change nothing and give
// no memory of the regexp. Longest and UnmarshalText change the regexp behind
// the pointer. SubexpNames gives a slice that the regexp keeps, and Copy gives
// a regexp with the same slice.
var regexpReads = map[string]bool{
	"AppendText": true, "Expand": true, "ExpandString": true,
	"Find": true, "FindAll": true, "FindAllIndex": true, "FindAllString": true,
	"FindAllStringIndex": true, "FindAllStringSubmatch": true, "FindAllStringSubmatchIndex": true,
	"FindAllSubmatch": true, "FindAllSubmatchIndex": true, "FindIndex": true,
	"FindReaderIndex": true, "FindReaderSubmatchIndex": true, "FindString": true,
	"FindStringIndex": true, "FindStringSubmatch": true, "FindStringSubmatchIndex": true,
	"FindSubmatch": true, "FindSubmatchIndex": true, "LiteralPrefix": true,
	"MarshalText": true, "Match": true, "MatchReader": true, "MatchString": true,
	"NumSubexp": true, "ReplaceAll": true, "ReplaceAllFunc": true, "ReplaceAllLiteral": true,
	"ReplaceAllLiteralString": true, "ReplaceAllString": true, "ReplaceAllStringFunc": true,
	"Split": true, "String": true, "SubexpIndex": true,
}

// regexpInit gives the pattern of regexp.MustCompile(p), if e is such a call
// with a constant p.
func regexpInit(info *types.Info, e ast.Expr) (string, bool) {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || len(c.Args) != 1 || !isPkgFunc(info, c, "regexp", "MustCompile") {
		return "", false
	}
	v := info.Types[c.Args[0]].Value
	if v == nil || v.Kind() != constant.String {
		return "", false
	}
	return constant.StringVal(v), true
}

// constRegexps gives the package-level variables that are a constant of the
// model: `var re = regexp.MustCompile("…")`, with the type *regexp.Regexp.
//
// A *Regexp is a pointer, and Longest changes what it points to. The model has
// a value, so no code may reach the pointer other than to read it, also not
// code that the model leaves out. So each use of the variable in the package
// must be a call or a value of a method in regexpReads (which panics or not as
// the model says), or a comparison with nil. No other package sees the
// variable, because it is not exported.
func (t *translator) constRegexps() map[types.Object]bool {
	if t.regexpVars != nil {
		return t.regexpVars
	}
	t.regexpVars = map[types.Object]bool{}
	for _, file := range t.files {
		for _, d := range file.Decls {
			gd, ok := d.(*ast.GenDecl)
			if !ok || gd.Tok != token.VAR {
				continue
			}
			for _, s := range gd.Specs {
				vs := s.(*ast.ValueSpec)
				if len(vs.Values) != len(vs.Names) {
					continue
				}
				for i, n := range vs.Names {
					obj := t.info.Defs[n]
					if obj == nil || n.IsExported() || n.Name == "_" {
						continue
					}
					ptr, ok := types.Unalias(obj.Type()).(*types.Pointer)
					if !ok || !isRegexpType(ptr.Elem()) {
						continue
					}
					if _, ok := regexpInit(t.info, vs.Values[i]); ok {
						t.regexpVars[obj] = true
					}
				}
			}
		}
	}
	if len(t.regexpVars) == 0 {
		return t.regexpVars
	}
	read := map[*ast.Ident]bool{}
	mark := func(e ast.Expr) {
		if id, ok := ast.Unparen(e).(*ast.Ident); ok {
			read[id] = true
		}
	}
	for _, file := range t.files {
		ast.Inspect(file, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.SelectorExpr:
				if s := t.info.Selections[n]; s != nil && s.Kind() == types.MethodVal && regexpReads[n.Sel.Name] {
					mark(n.X)
				}
			case *ast.BinaryExpr:
				if n.Op == token.EQL || n.Op == token.NEQ {
					if isNil(t.info, n.Y) {
						mark(n.X)
					}
					if isNil(t.info, n.X) {
						mark(n.Y)
					}
				}
			}
			return true
		})
	}
	// Uses has each name of the package, wherever it is.
	for id, obj := range t.usesInCode() {
		if t.regexpVars[obj] && !read[id] {
			delete(t.regexpVars, obj)
		}
	}
	return t.regexpVars
}

// checkRegexpVar records an error for a pattern of a package-level variable
// that is not a constant of the model, and tells if there is one.
func (t *translator) checkRegexpVar(e ast.Expr) bool {
	p, _ := regexpInit(t.info, e)
	arg := ast.Unparen(e).(*ast.CallExpr).Args[0]
	if _, err := regexp.Compile(p); err != nil {
		t.unsupported(arg, "a package-level regexp.MustCompile of a pattern that does not compile (the program panics when it starts)")
		return true
	}
	if regexpSubsetError(p) != "" {
		t.checkRegexpPattern(arg)
		return true
	}
	return false
}

// docPattern is a pattern for a comment of Lean. A space between each - and /
// that are next to each other keeps the pattern from opening or closing a
// comment. A replacement of the pairs is not enough: it can make new ones.
func docPattern(p string) string {
	var b strings.Builder
	var last rune
	for _, r := range strconv.QuoteToASCII(p) {
		if last == '-' && r == '/' || last == '/' && r == '-' {
			b.WriteByte(' ')
		}
		b.WriteRune(r)
		last = r
	}
	return b.String()
}
