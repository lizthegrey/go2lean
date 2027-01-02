package diff

import (
	"errors"
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// The differential test of copies of pointers (issue #1569). It makes random Go
// functions over linked nodes: they copy pointers to variables, fields and new
// nodes, walk a list, write through each name, and call helpers and each other,
// in branches, loops and function literals. The caller can keep an old name for
// a node, or get a pointer back, and reads all the memory after the call. Each
// function that go2lean accepts must give the same results in Go and in the
// Lean model. go2lean rejects most of them, because two names for one node with
// a write between the reads are common here.
//
// The programs depend only on their number. Set GO2LEAN_PTR_N and
// GO2LEAN_PTR_FROM to run others: a run of 6,000 found #1581.

// ptrTypes are the types and the helpers of the programs.
const ptrTypes = `package ptrgen

type M struct{ x int }

type N struct {
	v    int
	next *N
	w    *M
}

type L struct {
	head, tail *N
	m          *M
	n          int
}

func newN(a int) *N {
	return &N{v: a, w: &M{x: a + 1}, next: &N{v: a + 2, w: &M{x: a + 3}, next: &N{v: a + 4}}}
}

func newL(a int) *L {
	return &L{head: newN(a), tail: newN(a + 10), m: &M{x: a + 20}, n: a}
}

func digN(p *N) int {
	d := 0
	for range 6 {
		if p == nil {
			return d*7 + 1
		}
		d = d*7 + p.v
		if p.w != nil {
			d = d*7 + p.w.x
		}
		p = p.next
	}
	return d
}

func digL(l *L) int {
	d := digN(l.head)*3 + digN(l.tail)*5 + l.n
	if l.m != nil {
		d = d*7 + l.m.x
	}
	return d
}

func setV(p *N, c int) {
	if p != nil {
		p.v = c
	}
}

func setX(m *M, c int) {
	if m != nil {
		m.x = c
	}
}

func getV(p *N) int {
	if p == nil {
		return 3
	}
	return p.v
}

func getX(m *M) int {
	if m == nil {
		return 4
	}
	return m.x
}

func bump(l *L) int {
	l.n++
	if l.head != nil {
		l.head.v += 5
	}
	return l.n
}

func deepX(p *N, c int) {
	if p != nil && p.w != nil {
		p.w.x = c
	}
}

func cut(l *L) {
	if l.head != nil {
		l.head = l.head.next
	}
}

func push(l *L, c int) {
	l.head = &N{v: c, next: l.head}
}

// These put a parameter in another one (issue #1620).
func setHead(l *L, p *N) {
	l.head = p
}

func setM(l *L, m *M) {
	l.m = m
}

func link(p, q *N) {
	if p != nil {
		p.next = q
	}
}

func wrap(l *L, p *N, m *M) {
	l.tail = &N{v: 60, next: p, w: m}
}
`

// ptrGen writes the statements of one function.
type ptrGen struct {
	r     *rand.Rand
	b     strings.Builder
	c     int
	depth int
	ns    []string // *N variables
	ms    []string // *M variables
	next  int
	sub   string // the call of the second function
}

func (g *ptrGen) pick(xs []string) string { return xs[g.r.Intn(len(xs))] }
func (g *ptrGen) num() string             { g.c++; return strconv.Itoa(30 + g.c) }
func (g *ptrGen) line(f string, a ...any) {
	fmt.Fprintf(&g.b, "%s%s\n", strings.Repeat("\t", g.depth+1), fmt.Sprintf(f, a...))
}

// nplace is a place of type *N with the guard for its path.
func (g *ptrGen) nplace() (guard, e string) {
	switch g.r.Intn(6) {
	case 0:
		return "", "l.head"
	case 1:
		return "", g.pick([]string{"k.head", "l.tail", "p"})
	case 2:
		v := g.pick(g.ns)
		return v + " != nil", v + ".next"
	case 3:
		return "l.head != nil", "l.head.next"
	}
	return "", g.pick(g.ns)
}

func (g *ptrGen) mplace() (guard, e string) {
	switch g.r.Intn(4) {
	case 0:
		return "", g.pick([]string{"l.m", "k.m", "o"})
	case 1:
		v := g.pick(g.ns)
		return v + " != nil", v + ".w"
	case 2:
		return "l.head != nil", "l.head.w"
	}
	return "", g.pick(g.ms)
}

func (g *ptrGen) nval() (guard, e string) {
	switch g.r.Intn(9) {
	case 0:
		return "", "nil"
	case 1:
		return "", "&N{v: " + g.num() + "}"
	case 2:
		gd, p := g.nplace()
		return gd, "&N{v: " + g.num() + ", next: " + p + "}"
	case 3:
		gd, p := g.mplace()
		return gd, "&N{v: " + g.num() + ", w: " + p + "}"
	}
	return g.nplace()
}

func (g *ptrGen) mval() (guard, e string) {
	switch g.r.Intn(6) {
	case 0:
		return "", "&M{x: " + g.num() + "}"
	}
	return g.mplace()
}

func join(a ...string) string {
	var out []string
	for _, x := range a {
		if x != "" {
			out = append(out, x)
		}
	}
	return strings.Join(out, " && ")
}

func (g *ptrGen) guarded(guard, f string, a ...any) {
	if guard == "" {
		g.line(f, a...)
		return
	}
	g.line("if %s {", guard)
	g.depth++
	g.line(f, a...)
	g.depth--
	g.line("}")
}

func (g *ptrGen) block(n int) {
	g.depth++
	ns, ms := len(g.ns), len(g.ms)
	for range n {
		g.stmt()
	}
	g.ns, g.ms = g.ns[:ns], g.ms[:ms]
	g.depth--
}

func (g *ptrGen) stmt() {
	switch k := g.r.Intn(34); {
	case k < 5: // a copy into a new variable
		if g.r.Intn(3) == 0 {
			gd, e := g.mval()
			v := fmt.Sprintf("m%d", g.next)
			g.next++
			if gd != "" {
				g.line("var %s *M", v)
				g.guarded(gd, "%s = %s", v, e)
			} else {
				g.line("%s := %s", v, e)
			}
			g.line("x += getX(%s)", v)
			g.ms = append(g.ms, v)
			return
		}
		gd, e := g.nval()
		v := fmt.Sprintf("q%d", g.next)
		g.next++
		if gd != "" || e == "nil" {
			g.line("var %s *N", v)
			g.guarded(gd, "%s = %s", v, e)
		} else {
			g.line("%s := %s", v, e)
		}
		g.line("x += getV(%s)", v)
		g.ns = append(g.ns, v)
	case k < 8 && g.r.Intn(4) == 0: // a parameter that is nil from here on (issue #1624)
		g.line("%s = nil", g.pick([]string{"p", "p", "o"}))
	case k < 8: // a copy into a variable
		gd, e := g.nval()
		g.guarded(gd, "%s = %s", g.pick(g.ns), e)
	case k < 9:
		gd, e := g.mval()
		g.guarded(gd, "%s = %s", g.pick(g.ms), e)
	case k < 12: // a store
		gd, e := g.nval()
		gp, p := g.nplace()
		g.guarded(join(gd, gp), "%s = %s", p, e)
	case k < 13:
		gd, e := g.mval()
		gp, p := g.mplace()
		g.guarded(join(gd, gp), "%s = %s", p, e)
	case k < 17: // a write
		gd, p := g.nplace()
		g.guarded(join(gd, p+" != nil"), "%s.v = %s", p, g.num())
	case k < 19:
		gd, p := g.mplace()
		g.guarded(join(gd, p+" != nil"), "%s.x = %s", p, g.num())
	case k < 22: // a read
		gd, p := g.nplace()
		g.guarded(join(gd, p+" != nil"), "x = x*3 + %s.v", p)
	case k < 23:
		gd, p := g.mplace()
		g.guarded(join(gd, p+" != nil"), "x = x*3 + %s.x", p)
	case k < 26 && g.sub != "" && g.r.Intn(2) == 0:
		g.line("%s(l, k, %s, %s, x)", g.sub, g.pick(g.ns), g.pick(g.ms))
	case k < 26: // a call
		switch g.r.Intn(13) {
		case 0:
			g.line("x += bump(%s)", g.pick([]string{"l", "k"}))
		case 1:
			g.line("cut(%s)", g.pick([]string{"l", "k"}))
		case 2:
			g.line("push(l, %s)", g.num())
		case 3:
			gd, p := g.mplace()
			g.guarded(gd, "setX(%s, %s)", p, g.num())
		case 4:
			gd, p := g.nplace()
			g.guarded(gd, "deepX(%s, %s)", p, g.num())
		case 5:
			gd, p := g.nplace()
			g.guarded(gd, "x = x*3 + digN(%s)", p)
		case 6:
			gd, p := g.nplace()
			g.guarded(gd, "setHead(%s, %s)", g.pick([]string{"l", "k"}), p)
		case 7:
			gd, p := g.mplace()
			g.guarded(gd, "setM(%s, %s)", g.pick([]string{"l", "k"}), p)
		case 8:
			gd, p := g.nplace()
			g.guarded(gd, "link(%s, %s)", g.pick(g.ns), p)
		case 9:
			g.line("wrap(%s, %s, %s)", g.pick([]string{"l", "k"}), g.pick(g.ns), g.pick(g.ms))
		default:
			gd, p := g.nplace()
			g.guarded(gd, "setV(%s, %s)", p, g.num())
		}
	case k < 27: // a copy and a write in one statement
		gd, p := g.nplace()
		switch g.r.Intn(3) {
		case 0:
			g.guarded(gd, "%s, x = %s, bump(l)", g.pick(g.ns), p)
		case 1:
			g.guarded(gd, "x, %s = bump(l), %s", g.pick(g.ns), p)
		case 2:
			a, b := g.pick(g.ns), g.pick(g.ns)
			g.line("%s, %s = %s, %s", a, b+"", b, a)
		}
	case k < 29: // a branch
		if g.depth > 1 {
			return
		}
		g.line("if x%%2 == 0 {")
		g.block(1 + g.r.Intn(2))
		if g.r.Intn(2) == 0 {
			g.line("} else {")
			g.block(1 + g.r.Intn(2))
		}
		g.line("}")
	case k < 31: // a walk
		if g.depth > 1 {
			return
		}
		v := fmt.Sprintf("c%d", g.next)
		g.next++
		gd, p := g.nplace()
		if gd != "" {
			p = "l.head"
		}
		g.line("%s := %s", v, p)
		g.line("for range 4 {")
		g.line("\tif %s == nil {", v)
		g.line("\t\tbreak")
		g.line("\t}")
		g.ns = append(g.ns, v)
		if g.r.Intn(2) == 0 {
			g.depth++
			g.line("x = x*3 + %s.v", v)
			g.depth--
		}
		g.block(1 + g.r.Intn(2))
		g.line("\tif %s != nil {", v)
		g.line("\t\t%s = %s.next", v, v)
		g.line("\t}")
		g.ns = g.ns[:len(g.ns)-1]
		g.line("}")
	case k < 32:
		if g.depth > 1 {
			return
		}
		g.line("for range 2 {")
		g.block(1 + g.r.Intn(3))
		g.line("}")
	case k < 33:
		gd, p := g.nplace()
		if gd == "" && g.depth == 0 && g.r.Intn(5) == 0 {
			g.line("defer setV(%s, %s)", p, g.num())
		}
	default:
		f := fmt.Sprintf("f%d", g.next)
		g.next++
		g.line("%s := func() {", f)
		g.block(1 + g.r.Intn(2))
		g.line("}")
		g.block(1)
		g.line("%s()", f)
	}
}

// ptrCase makes the program with a seed: a function, its caller Case_<name>, and
// in one of three a second function that the first one calls.
func ptrCase(name string, seed int64) aliasCase {
	r := rand.New(rand.NewSource(seed))
	var b strings.Builder
	fmt.Fprintf(&b, "package ptrgen\n\n")
	// fn makes a function of random statements. Some give a pointer too.
	fn := func(fname, sub string, min int) (ptr bool) {
		g := &ptrGen{r: r, ns: []string{"a"}, ms: []string{"b"}, sub: sub, c: len(sub)}
		g.line("a, b := %s, %s", g.pick([]string{"newN(4)", "p", "l.head", "l.tail"}), g.pick([]string{"&M{x: 5}", "o", "l.m"}))
		g.line("x += getV(a) + getX(b)")
		if r.Intn(6) == 0 {
			// The function writes a parameter, copies it and sets it to nil: the
			// caller gets the memory back that the copy can write (issue #1624).
			g.line("setV(p, %s)", g.num())
			g.line("a = p")
			g.line("p = nil")
		}
		for range min + r.Intn(4) {
			g.stmt()
		}
		ptr = r.Intn(4) == 0
		if ptr {
			g.line("return x, %s", g.pick(g.ns))
			fmt.Fprintf(&b, "func %s(l, k *L, p *N, o *M, x int) (int, *N) {\n%s}\n\n", fname, g.b.String())
		} else {
			g.line("return x")
			fmt.Fprintf(&b, "func %s(l, k *L, p *N, o *M, x int) int {\n%s}\n\n", fname, g.b.String())
		}
		return ptr
	}
	sub := ""
	if r.Intn(3) == 0 {
		sub = "sub_" + name
		if fn(sub, "", 1) {
			sub = "x, a = " + sub
		} else {
			sub = "x = " + sub
		}
	}
	ptr := fn("case_"+name, sub, 2)
	// The caller, with old names of the memory that it reads after the call.
	var pre, post string
	for i, e := range []string{"l.head", "l.head.next", "l.tail", "k.head", "p.next"} {
		if r.Intn(5) == 0 {
			pre += fmt.Sprintf("\th%d := %s\n", i, e)
			post += fmt.Sprintf(" + %d*digN(h%d)", 2*i+3, i)
		}
	}
	for i, e := range []string{"l.m", "l.head.w", "p.w"} {
		if r.Intn(7) == 0 {
			pre += fmt.Sprintf("\tj%d := %s\n", i, e)
			post += fmt.Sprintf(" + %d*getX(j%d)", 2*i+3, i)
		}
	}
	res, wr := "r", ""
	if ptr {
		res = "r, z"
		wr = "\tsetV(z, 91)\n"
		post += " + digN(z)"
	}
	fmt.Fprintf(&b, "func Case_%s() (int, int, int, int, int) {\n\tl, k, p, o := newL(1), newL(2), newN(3), &M{x: 9}\n%s", name, pre)
	fmt.Fprintf(&b, "\t%s := case_%s(l, k, p, o, %d)\n%s\treturn r%s, digL(l), digL(k), digN(p), getX(o)\n}\n", res, name, seed%2, wr, post)
	return aliasCase{name, b.String()}
}

func writePtrPkg(t *testing.T, dir string, cases []aliasCase) {
	t.Helper()
	files := map[string]string{"go.mod": "module ptrgen\n\ngo 1.24\n", "types.go": ptrTypes}
	for _, c := range cases {
		files["case_"+c.name+".go"] = c.src
	}
	for name, src := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
}

// envInt gives the number in the environment variable k, or d.
func envInt(k string, d int) int {
	if v, err := strconv.Atoi(os.Getenv(k)); err == nil {
		return v
	}
	return d
}

func TestPointerCopies(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	n, from := envInt("GO2LEAN_PTR_N", 1000), envInt("GO2LEAN_PTR_FROM", 0)
	var cases []aliasCase
	for i := from; i < from+n; i++ {
		// The p: Go builds a file case_386.go only for that architecture.
		cases = append(cases, ptrCase("p"+strconv.Itoa(i), int64(i)))
	}
	dir := t.TempDir()
	writePtrPkg(t, dir, cases)
	rejected := map[string]bool{}
	_, err := translate.Dir(dir, translate.Options{})
	var joined interface{ Unwrap() []error }
	if err != nil && !errors.As(err, &joined) {
		t.Fatal(err)
	}
	if joined != nil {
		for _, e := range joined.Unwrap() {
			var te *translate.Error
			if !errors.As(e, &te) {
				t.Fatal(e)
			}
			name, ok := strings.CutPrefix(strings.TrimSuffix(filepath.Base(te.Pos.Filename), ".go"), "case_")
			if !ok {
				t.Fatalf("an error outside the cases: %v", te)
			}
			rejected[name] = true
		}
	}
	var run []aliasCase
	for _, c := range cases {
		if !rejected[c.name] {
			run = append(run, c)
		}
	}
	t.Logf("%d programs, %d accepted", len(cases), len(run))
	// The test is not empty: about one program in five is accepted.
	if n >= 100 && len(run) < n/10 {
		t.Errorf("%d of %d programs are accepted, want %d or more", len(run), n, n/10)
	}
	const shards = 4
	for i := range shards {
		var part []aliasCase
		for j := i; j < len(run); j += shards {
			part = append(part, run[j])
		}
		if len(part) == 0 {
			continue
		}
		t.Run(strconv.Itoa(i), func(t *testing.T) {
			t.Parallel()
			dir := t.TempDir()
			writePtrPkg(t, dir, part)
			rep, err := Run(dir, Options{LeanDir: lean, Cases: 1, Seed: 1})
			if err != nil {
				t.Fatal(err)
			}
			if rep.Calls < len(part) {
				t.Errorf("%d calls, want %d or more", rep.Calls, len(part))
			}
			for _, m := range rep.Mismatches {
				for _, c := range part {
					if c.name == strings.TrimSuffix(strings.TrimPrefix(m.Call, "Case_"), "()") {
						t.Errorf("%s: Go %s, Lean %s\n%s", m.Call, m.Go, m.Lean, c.src)
					}
				}
			}
		})
	}
}
