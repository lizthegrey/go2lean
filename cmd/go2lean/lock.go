package main

import (
	"bufio"
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/printer"
	"go/token"
	"io"
	"os"
	"path/filepath"
	"slices"
	"sort"
	"strings"

	"github.com/kitproj/go2lean/internal/translate"
)

// contracts.lock (issue #299, guardrail version 1): the contracts of a Go
// module, so that a change to a contract fails `go2lean check`. There is one
// lock file for each module, next to go.mod. It has one entry for each
// function with a contract:
//
//	func <package, from the module root> <name>
//		sig <signature>
//		<kind> <text of the line>      (one for each locked //lean: line)
//		uses <kind> <name> <text>      (one for each definition that they name: lockuses.go)
//		body sha256:<hash>             (only for //lean:trusted)
//
// A function literal with a contract has an entry too (issue #956). Its name is F.v for the
// literal of the variable v in F, and F.func for one with no variable. The second one with the
// same name in F is F.v#2. F.loop is the contract before a loop, whose body is such a literal
// in the model.
//
// It keeps the text of the contract lines, not only a hash, so that version 2
// (#300) can compare the strength of two contracts with no new format.

const lockFile = "contracts.lock"

const lockHeader = `# contracts.lock: the //lean: contracts of this module, made by go2lean lock.
# go2lean check fails when a contract here is removed or made weaker or
# different (a requires or ensures change passes if Lean proves it at least as
# strong), or made trusted, may_panic or may_block. Only a person runs go2lean lock again and commits the
# result; an agent must never re-lock its own change (docs/agents.md).
lock 2
`

// lockedKinds are the //lean: lines that are part of the promise of a
// function. invariant and decreases help the proof and are not locked: the
// proof is still checked.
var lockedKinds = map[string]bool{
	"requires": true, "ensures": true, "always": true,
	"may_panic": true, "on_panic": true, "may_block": true, "trusted": true, "slice": true, "reads": true, "same_pointers": true, "weak": true,
	"callee": true, // requires and ensures of the copy of a called function (lockedLines)
}

type lockEntry struct {
	pkg, name, sig string
	lines          []string   // "kind text", the spaces normalized
	uses           []string   // "uses kind name text": the definitions that the lines name
	noUses         bool       // of a lock of a go2lean that did not write them (lock 1)
	body           string     // the hash of the body of a //lean:trusted function
	pos            string     // where it is: the Go position, or the line of the lock file
	goPkg          *goPackage // the package of a function in the code (nil in a lock)
	lit            string     // the function around it, for a function literal in the code
}

// display is F for a function of the root package, and pkg.F otherwise.
func (e *lockEntry) display() string {
	if e.pkg == "." {
		return e.name
	}
	return e.pkg + "." + e.name
}

func (e *lockEntry) key() string { return e.pkg + " " + e.name }

func (e *lockEntry) has(kind string) bool {
	for _, l := range e.lines {
		if l == kind || strings.HasPrefix(l, kind+" ") {
			return true
		}
	}
	return false
}

// scanContracts reads the contracts of the functions of a package, without
// type-checking it.
func scanContracts(pkg *goPackage, all lockPkgs) ([]*lockEntry, error) {
	names, err := translate.GoFiles(pkg.Dir)
	if errors.Is(err, translate.ErrNoGoFiles) {
		return nil, nil
	}
	if err != nil {
		return nil, err
	}
	rel := relPath(pkg)
	if rel == "" {
		rel = "."
	}
	fset := token.NewFileSet()
	var out []*lockEntry
	var files []*ast.File
	for _, n := range names {
		f, err := parser.ParseFile(fset, n, nil, parser.ParseComments|parser.SkipObjectResolution)
		if err != nil {
			return nil, err
		}
		files = append(files, f)
	}
	decls := all.add(pkg, rel, fset, files)
	for _, f := range files {
		src := &lockSrc{pkg: decls, imports: f.Imports}
		for _, d := range f.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok {
				continue
			}
			for _, e := range literalContracts(fset, f, fd) {
				e.pkg, e.goPkg = rel, pkg
				// A name of the function around it can have another meaning in the literal.
				e.uses = all.usesOf(src, e.lines, nil, localConsts(fset, src, fd))
				out = append(out, e)
			}
			if fd.Doc == nil {
				continue
			}
			e := &lockEntry{pkg: rel, name: funcName(fd), pos: displayPath(fset.Position(fd.Pos()).String()), goPkg: pkg}
			e.lines = lockedLines(fd.Doc)
			if len(e.lines) == 0 {
				continue
			}
			e.uses = all.usesOf(src, e.lines, paramNames(fd), nil)
			sigDecl := *fd
			sigDecl.Doc, sigDecl.Body = nil, nil
			e.sig = printNode(fset, &sigDecl)
			if e.has("trusted") && fd.Body != nil {
				sum := sha256.Sum256([]byte(printNode(fset, fd.Body)))
				e.body = "sha256:" + hex.EncodeToString(sum[:])
			}
			out = append(out, e)
		}
	}
	return out, nil
}

// lockedLines gives the lines of a comment that the lock has.
func lockedLines(g *ast.CommentGroup) (out []string) {
	for _, c := range g.List {
		rest, ok := strings.CutPrefix(c.Text, "//lean:")
		if !ok {
			continue
		}
		kind, text, _ := strings.Cut(foldSpaces(rest), " ")
		// Of the lines of a copy of a called function, those of its loop help the proof.
		if lockedKinds[kind] && (kind != "callee" || strings.HasPrefix(text, "requires ") || strings.HasPrefix(text, "ensures ")) {
			out = append(out, strings.TrimSpace(kind+" "+text))
		}
	}
	return out
}

// foldSpaces puts one space where a contract line has some, but not inside a string or a rune:
// "a b" and "a  b" are two strings.
func foldSpaces(s string) string {
	var b strings.Builder
	space := false
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c == ' ' || c == '\t' || c == '\r' {
			space = true
			continue
		}
		if space && b.Len() > 0 {
			b.WriteByte(' ')
		}
		space = false
		end := i + 1
		if c == '"' || c == '`' || c == '\'' {
			for end < len(s) && s[end] != c {
				if s[end] == '\\' && c != '`' {
					end++
				}
				end++
			}
			if end++; end > len(s) {
				end = i + 1 // not a literal, such as it's in the reason of //lean:may_block
			}
		}
		b.WriteString(s[i:end])
		i = end - 1
	}
	return b.String()
}

// literalContracts gives the contracts of the function literals in fd: the comments directly
// before a statement. The translator rejects one that is at another place, so each one counts
// here, also if this finds no literal for it.
func literalContracts(fset *token.FileSet, f *ast.File, fd *ast.FuncDecl) (out []*lockEntry) {
	if fd.Body == nil {
		return nil
	}
	count := map[string]int{}
	for _, g := range f.Comments {
		if g.Pos() < fd.Body.Pos() || g.End() > fd.Body.End() {
			continue
		}
		e := &lockEntry{lines: lockedLines(g), pos: displayPath(fset.Position(g.Pos()).String()), lit: funcName(fd)}
		if len(e.lines) == 0 {
			continue
		}
		name := "func"
		if n := nodeAfter(fset, fd.Body, g); n != nil {
			name, e.sig = literalIn(fset, n)
		}
		e.name = funcName(fd) + "." + name
		if count[name]++; count[name] > 1 {
			e.name += fmt.Sprintf("#%d", count[name])
		}
		out = append(out, e)
	}
	return out
}

// nodeAfter gives the statement, or the variable in a var ( … ), that starts on the line after
// the comment.
func nodeAfter(fset *token.FileSet, body ast.Node, g *ast.CommentGroup) (at ast.Node) {
	line := fset.Position(g.End()).Line + 1
	ast.Inspect(body, func(n ast.Node) bool {
		if at != nil || n == nil {
			return false
		}
		_, isStmt := n.(ast.Stmt)
		_, isSpec := n.(*ast.ValueSpec)
		if (isStmt || isSpec) && n.Pos() > g.End() && fset.Position(n.Pos()).Line == line {
			at = n
			return false
		}
		return true
	})
	return at
}

// literalIn gives the name of the variable that the statement n gives a function literal, or
// "func", and the type of the literal. It gives "loop" for a loop.
func literalIn(fset *token.FileSet, n ast.Node) (name, sig string) {
	name = "func"
	for {
		l, ok := n.(*ast.LabeledStmt)
		if !ok {
			break
		}
		n = l.Stmt
	}
	var typ ast.Expr // the type of the variable, if it gets the literal later
	switch s := n.(type) {
	case *ast.ForStmt, *ast.RangeStmt:
		return "loop", ""
	case *ast.AssignStmt:
		if id, ok := s.Lhs[0].(*ast.Ident); ok && len(s.Lhs) == 1 && isFuncLit(s.Rhs[0]) {
			name = id.Name
		}
	case *ast.DeclStmt:
		if d, ok := s.Decl.(*ast.GenDecl); ok && len(d.Specs) == 1 {
			if vs, ok := d.Specs[0].(*ast.ValueSpec); ok && len(vs.Names) == 1 {
				name, typ = vs.Names[0].Name, vs.Type
			}
		}
	case *ast.ValueSpec:
		if len(s.Names) == 1 {
			name, typ = s.Names[0].Name, s.Type
		}
	}
	ast.Inspect(n, func(n ast.Node) bool {
		if lit, ok := n.(*ast.FuncLit); ok && sig == "" {
			sig = printNode(fset, lit.Type)
		}
		return sig == ""
	})
	if sig == "" && typ != nil {
		sig = printNode(fset, typ)
	}
	return name, sig
}

func isFuncLit(e ast.Expr) bool {
	_, ok := ast.Unparen(e).(*ast.FuncLit)
	return ok
}

// printNode prints a node on one line, with the spaces normalized, so that
// formatting does not change it (comments are not a part of it).
func printNode(fset *token.FileSet, n ast.Node) string {
	if _, ok := n.(*ast.BlockStmt); ok {
		// Not collapsed: a string literal can hold spaces. Without the
		// positions, the printer lays the code out the same way each time.
		return rawNode(token.NewFileSet(), n)
	}
	return strings.Join(strings.Fields(rawNode(fset, n)), " ")
}

// rawNode prints a node as gofmt does.
func rawNode(fset *token.FileSet, n ast.Node) string {
	var b bytes.Buffer
	cfg := printer.Config{Mode: printer.UseSpaces, Tabwidth: 8}
	if err := cfg.Fprint(&b, fset, n); err != nil {
		return err.Error()
	}
	return b.String()
}

// funcName is F for a function and T.M for a method.
func funcName(fd *ast.FuncDecl) string {
	if fd.Recv == nil || len(fd.Recv.List) == 0 {
		return fd.Name.Name
	}
	t := fd.Recv.List[0].Type
	for {
		switch x := t.(type) {
		case *ast.StarExpr:
			t = x.X
			continue
		case *ast.ParenExpr:
			t = x.X
			continue
		case *ast.IndexExpr:
			t = x.X
			continue
		case *ast.IndexListExpr:
			t = x.X
			continue
		case *ast.Ident:
			return x.Name + "." + fd.Name.Name
		}
		return fd.Name.Name
	}
}

func formatLock(entries []*lockEntry) string {
	sort.Slice(entries, func(i, j int) bool { return entries[i].key() < entries[j].key() })
	var b strings.Builder
	b.WriteString(lockHeader)
	for _, e := range entries {
		fmt.Fprintf(&b, "\nfunc %s %s\n", e.pkg, e.name)
		if e.sig != "" {
			fmt.Fprintf(&b, "\tsig %s\n", e.sig)
		}
		for _, l := range e.lines {
			fmt.Fprintf(&b, "\t%s\n", l)
		}
		for _, u := range e.uses {
			fmt.Fprintf(&b, "\t%s\n", u)
		}
		if e.noUses {
			b.WriteString("\tuses unknown\n")
		}
		if e.body != "" {
			fmt.Fprintf(&b, "\tbody %s\n", e.body)
		}
	}
	return b.String()
}

// readLock reads a lock file. The positions of its entries are "path:line".
func readLock(path string) ([]*lockEntry, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	var out []*lockEntry
	var cur *lockEntry
	sc := bufio.NewScanner(f)
	sc.Buffer(nil, 1<<20)
	version := 0
	for n := 1; sc.Scan(); n++ {
		line := sc.Text()
		bad := func() error {
			return fmt.Errorf("%s:%d: not a line of a lock file: %q (run go2lean lock to make it again)", displayPath(path), n, line)
		}
		switch {
		case line == "" || strings.HasPrefix(line, "#"):
		case line == "lock 1":
			version = 1
		case line == "lock 2":
			version = 2
		case strings.HasPrefix(line, "lock "):
			return nil, fmt.Errorf("%s:%d: a lock file of a newer go2lean (%q)", displayPath(path), n, line)
		case strings.HasPrefix(line, "func "):
			parts := strings.Fields(line)
			if len(parts) != 3 {
				return nil, bad()
			}
			cur = &lockEntry{pkg: parts[1], name: parts[2], pos: fmt.Sprintf("%s:%d", displayPath(path), n), noUses: version == 1}
			out = append(out, cur)
		case strings.HasPrefix(line, "\t") && cur != nil:
			kind, text, _ := strings.Cut(line[1:], " ")
			switch {
			case kind == "sig":
				cur.sig = text
			case kind == "body":
				cur.body = text
			case line == "\tuses unknown":
				cur.noUses = true
			case kind == "uses" && len(strings.Fields(text)) >= 2:
				cur.uses = append(cur.uses, line[1:])
			case lockedKinds[kind]:
				cur.lines = append(cur.lines, strings.TrimSpace(line))
			default:
				return nil, bad()
			}
		default:
			return nil, bad()
		}
	}
	if err := sc.Err(); err != nil {
		return nil, err
	}
	if version == 0 {
		return nil, fmt.Errorf("%s: no \"lock 2\" line: it is not a lock file of go2lean (run go2lean lock to make it again)", displayPath(path))
	}
	return out, nil
}

// lockProblems compares the lock with the contracts in the code, for the
// functions of the packages that were scanned (and for the packages that are
// gone). fails are changes that fail the build; notes only report; pending
// are changes of a requires or ensures line that pass if the new contract is
// at least as strong as the old one (guardrail version 2, see lockcmp.go),
// which check decides when it has built the model.
func lockProblems(lock, code []*lockEntry, scanned func(pkg string) bool) (fails, notes []string, pending []*lockCmp) {
	byKey := map[string]*lockEntry{}
	for _, e := range code {
		byKey[e.key()] = e
	}
	locked := map[string]bool{}
	noUses := 0
	for _, old := range lock {
		locked[old.key()] = true
		if !scanned(old.pkg) {
			continue
		}
		cur := byKey[old.key()]
		if cur == nil {
			fails = append(fails, fmt.Sprintf("%s: the contract of %s is removed (the function or its contract is gone)", old.pos, old.display()))
			continue
		}
		who := fmt.Sprintf("%s: %s", cur.pos, cur.display())
		var why []string
		// These are weaker when added. Removed, they are stronger.
		for _, k := range []string{"trusted", "may_panic", "may_block", "weak"} {
			if cur.has(k) && !old.has(k) {
				why = append(why, "it is now //lean:"+k)
			}
		}
		if cur.sig != old.sig {
			why = append(why, fmt.Sprintf("the signature changed from %q to %q", old.sig, cur.sig))
		}
		if old.has("trusted") && cur.has("trusted") && old.body != cur.body {
			why = append(why, "the body of a //lean:trusted function changed: its proofs rest on it")
		}
		if !old.noUses {
			if p := usesProblem(old, cur); p != "" {
				why = append(why, p)
			}
		} else if len(cur.uses) > 0 {
			noUses++
		}
		// The lines that are compared by strength: requires and ensures.
		// Any other line (always, trusted, slice, may_panic, may_block, weak) must be the
		// same, apart from the removal of may_panic, of may_block, of weak and of
		// all on_panic lines, which makes the contract stronger.
		var oldC, curC, oldO, curO []string
		for _, l := range old.lines {
			if comparedKind(l) {
				oldC = append(oldC, l)
			} else {
				oldO = append(oldO, l)
			}
		}
		for _, l := range cur.lines {
			if comparedKind(l) {
				curC = append(curC, l)
			} else {
				curO = append(curO, l)
			}
		}
		removed, added := multisetDiff(oldO, curO)
		for _, l := range removed {
			if l == "may_panic" || isMayBlock(l) || strings.HasPrefix(l, "weak") || strings.HasPrefix(l, "on_panic ") && !cur.has("on_panic") || strings.HasPrefix(l, "callee requires ") {
				continue // the contract is stronger
			}
			why = append(why, fmt.Sprintf("the line //lean:%s is gone or changed", l))
		}
		for _, l := range added {
			if l == "may_panic" || isMayBlock(l) || strings.HasPrefix(l, "weak") || strings.HasPrefix(l, "trusted") || strings.HasPrefix(l, "callee ensures ") {
				continue // reported above, or stronger
			}
			why = append(why, fmt.Sprintf("the line //lean:%s is new or changed", l))
		}
		if len(why) == 0 {
			oldReq, curReq := kindLines(oldC, "requires"), kindLines(curC, "requires")
			oldEns, curEns := kindLines(oldC, "ensures"), kindLines(curC, "ensures")
			if !equalMultiset(oldReq, curReq) || !equalMultiset(oldEns, curEns) {
				switch {
				case old.has("trusted") || cur.has("trusted"):
					why = append(why, "the contract of a //lean:trusted function changed: it is an assumption, so it needs a new lock")
				case subMultiset(curReq, oldReq) && subMultiset(oldEns, curEns):
					// Fewer requires lines and more ensures lines: the new
					// contract is the old one with a weaker precondition and
					// more promises. No proof is needed.
					notes = append(notes, fmt.Sprintf("%s differs from the lock, and is at least as strong (%s); go2lean lock records it", who, lineDiff(oldC, curC)))
				case cur.lit != "":
					why = append(why, "the contract of a function literal changed ("+lineDiff(oldC, curC)+"), and go2lean does not compare the strength of two of them: it needs a new lock")
				default:
					pending = append(pending, &lockCmp{old: old, cur: cur})
				}
			}
		}
		if len(why) > 0 {
			fails = append(fails, who+" differs from the lock: "+strings.Join(why, "; "))
		}
	}
	if noUses > 0 {
		notes = append(notes, fmt.Sprintf("%s is from an older go2lean: for %d contracts it does not have the constants and the //lean:def functions that they use, so a change to one of these is not detected (go2lean lock adds them)", lockFile, noUses))
	}
	for _, e := range code {
		if e.lit != "" && !locked[e.key()] && slices.ContainsFunc(lock, func(old *lockEntry) bool {
			return old.pkg == e.pkg && strings.HasPrefix(old.name, e.lit+".")
		}) {
			// The name of a literal says nothing: the old contract can be on a new literal, and
			// this one be the locked one, made weaker.
			fails = append(fails, fmt.Sprintf("%s: %s is a function literal with a contract that %s does not have, and it has others of %s: it can be one of them with a new name and a weaker contract, so it needs a new lock", e.pos, e.display(), lockFile, e.lit))
			continue
		}
		if !locked[e.key()] {
			notes = append(notes, fmt.Sprintf("%s: %s has a contract that %s does not have (it only adds a guarantee; go2lean lock adds it)", e.pos, e.display(), lockFile))
		}
	}
	sort.Strings(fails)
	sort.Strings(notes)
	return fails, notes, pending
}

// multisetDiff gives the elements of a that b lacks, and of b that a lacks.
// The order of the lines does not matter.
func multisetDiff(a, b []string) (onlyA, onlyB []string) {
	count := map[string]int{}
	for _, s := range a {
		count[s]++
	}
	for _, s := range b {
		if count[s] > 0 {
			count[s]--
		} else {
			onlyB = append(onlyB, s)
		}
	}
	for _, s := range a {
		if count[s] > 0 {
			count[s]--
			onlyA = append(onlyA, s)
		}
	}
	return onlyA, onlyB
}

// moduleScan is the packages of one module, and their contracts.
type moduleScan struct {
	root    string
	pkgs    map[string]bool // the scanned packages, by path from the root
	entries []*lockEntry
}

// scanModules reads the contracts of the packages of the arguments (all the
// packages that a pattern gives, with or without contracts), by module.
func scanModules(args []string) ([]*moduleScan, error) {
	pkgs, err := goPackagesAll(args, true)
	if err != nil {
		return nil, err
	}
	var out []*moduleScan
	all := lockPkgs{}
	byRoot := map[string]*moduleScan{}
	for _, p := range pkgs {
		m := byRoot[p.Module.Dir]
		if m == nil {
			m = &moduleScan{root: p.Module.Dir, pkgs: map[string]bool{}}
			byRoot[p.Module.Dir] = m
			out = append(out, m)
		}
		es, err := scanContracts(p, all)
		if err != nil {
			return nil, err
		}
		rel := relPath(p)
		if rel == "" {
			rel = "."
		}
		m.pkgs[rel] = true
		m.entries = append(m.entries, es...)
	}
	return out, nil
}

// pkgGone tells if the directory of a package of the lock is gone.
func (m *moduleScan) scanned(pkg string) bool {
	if m.pkgs[pkg] {
		return true
	}
	_, err := os.Stat(filepath.Join(m.root, filepath.FromSlash(pkg)))
	return err != nil
}

// lockCmd is go2lean lock: it writes contracts.lock of each module.
func lockCmd(args []string, stdout io.Writer) error {
	mods, err := scanModules(args)
	if err != nil {
		return err
	}
	for _, m := range mods {
		path := filepath.Join(m.root, lockFile)
		entries := m.entries
		// The packages that were not scanned keep their entries.
		if old, err := readLock(path); err == nil {
			for _, e := range old {
				if !m.scanned(e.pkg) {
					entries = append(entries, e)
				}
			}
		} else if !errors.Is(err, os.ErrNotExist) {
			return err
		}
		if err := os.WriteFile(path, []byte(formatLock(entries)), 0o644); err != nil {
			return err
		}
		fmt.Fprintf(stdout, "%s: %d contracts locked. Commit it; a person must approve each change to it.\n", displayPath(path), len(entries))
	}
	return nil
}

// checkLock compares the contracts of the packages with the lock file of
// each module. It reports the changes, and returns an error if one of them
// fails the build. It also gives the changes that pass if the new contract
// is at least as strong as the old one: checkStronger decides them once the
// model is built.
func checkLock(args []string, stdout, stderr io.Writer) ([]*lockCmp, error) {
	mods, err := scanModules(args)
	if err != nil {
		return nil, err
	}
	var pending []*lockCmp
	failed := 0
	for _, m := range mods {
		path := filepath.Join(m.root, lockFile)
		lock, err := readLock(path)
		if errors.Is(err, os.ErrNotExist) {
			fmt.Fprintf(stdout, "go2lean check: no %s in %s, so a change to a contract is not detected. Run go2lean lock ./... and commit it, or pass -no-lock to hide this.\n", lockFile, displayPath(m.root))
			continue
		}
		if err != nil {
			return nil, err
		}
		fails, notes, pend := lockProblems(lock, m.entries, m.scanned)
		pending = append(pending, pend...)
		for _, n := range notes {
			fmt.Fprintln(stdout, "note:", n)
		}
		for _, f := range fails {
			fmt.Fprintln(stderr, f)
		}
		failed += len(fails)
	}
	if failed > 0 {
		return nil, fmt.Errorf("%d contracts differ from %s. If a person accepts them, they run go2lean lock and commit it; an agent must not. To work locally, pass -no-lock", failed, lockFile)
	}
	return pending, nil
}

// isMayBlock tells if a line is //lean:may_block, which can have a reason.
func isMayBlock(l string) bool { return l == "may_block" || strings.HasPrefix(l, "may_block ") }
