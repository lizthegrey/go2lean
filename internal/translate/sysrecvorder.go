package translate

import (
	"cmp"
	"go/ast"
	"slices"
	"strconv"
	"strings"
)

// A data race that only the result of a receive shows (issue #1348).
//
// The search for a data race looks for a state with both uses of the memory.
// That is right if each order between two steps that the program can see is
// also an order of Go's memory model. It is not for two receives from one
// buffered channel: the value, or the ok, of a receive can show that another
// goroutine has received before it, and Go orders the k-th receive only after
// the k-th send (or the close) and before the send k+capacity.
//
// Take a run of Go with a data race, and of it only the steps that Go orders
// before one of the two uses. The model can run these steps, in the same
// order, and is then in a state with both uses, if each step has the result
// that it had in Go. Only a receive from a buffered channel can have another
// result: one where the steps do not have an earlier receive from the channel.
// (A receive from an unbuffered channel is one step with its send. A send has
// no result, and there is room for it: the receive that made the room is
// before it. The default case of a select is issue #941.)
//
// A send and a close of one channel that only such a result orders are a race
// too, for Go's race detector (issue #1378). See syscloseorder.go.
//
// So a program is an error if it has all of these:
//
//   - a receive from a buffered channel whose value is used, or whose ok is
//     used and the program closes the channel;
//   - another receive from the same channel, in another goroutine, and no go
//     statement orders the two;
//   - two uses of one cell of shared memory, or an Add and a Wait of one
//     WaitGroup, that can be a data race: in two goroutines, at least one is a
//     write, not both are atomic, and no go statement orders the two; or a send
//     and a close of one channel that nothing orders (closeOrder).
//
// The search is over the instructions, so it has each receive and each use of
// memory that the model has. It follows each call and each go statement from
// the entry function, and each channel, address and WaitGroup from its make to
// its uses through the variables and the arguments. One that comes from another
// place (memory, a result, a slice) can be each one of its kind.

// sysTerm is a term of the Lean code of an instruction: a head and its
// arguments. The head of a list is "[".
type sysTerm struct {
	head string
	args []sysTerm
}

// parseSysTerm reads the Lean code of an instruction.
func parseSysTerm(code string) sysTerm {
	for _, p := range []string{"(", ")", "[", "]", ","} {
		code = strings.ReplaceAll(code, p, " "+p+" ")
	}
	toks := strings.Fields(code)
	var apply func() sysTerm
	atom := func() sysTerm {
		tok := toks[0]
		toks = toks[1:]
		switch tok {
		case "(":
			x := apply()
			toks = toks[1:] // )
			return x
		case "[":
			list := sysTerm{head: "["}
			for toks[0] != "]" {
				list.args = append(list.args, apply())
				if toks[0] == "," {
					toks = toks[1:]
				}
			}
			toks = toks[1:]
			return list
		}
		return sysTerm{head: tok}
	}
	apply = func() sysTerm {
		x := atom()
		for len(toks) > 0 && toks[0] != ")" && toks[0] != "]" && toks[0] != "," {
			x.args = append(x.args, atom())
		}
		return x
	}
	return apply()
}

// num gives the number of an argument.
func (x sysTerm) num(i int) int {
	n, _ := strconv.Atoi(x.args[i].head)
	return n
}

// reads calls f for each variable that the term reads.
func (x sysTerm) reads(f func(v int)) {
	if x.head == ".var" {
		f(x.num(0))
		return
	}
	for _, a := range x.args {
		a.reads(f)
	}
}

// sysStep is one part of the way from the start of the program to an
// instruction: a loop (L), a call (C), a go statement (G) or the instruction
// (I). lo and hi are its instructions in the function.
type sysStep struct {
	kind   byte
	lo, hi int
}

// sysPath is that way. A loop comes before the steps in it.
type sysPath []sysStep

func commonPath(a, b sysPath) sysPath {
	n := 0
	for n < len(a) && n < len(b) && a[n] == b[n] {
		n++
	}
	return a[:n]
}

func (p sysPath) hasLoop() bool {
	return slices.ContainsFunc(p, func(s sysStep) bool { return s.kind == 'L' })
}

// goroutine gives the way to the start of the goroutine of the instruction.
func (p sysPath) goroutine() sysPath {
	for i := len(p) - 1; i >= 0; i-- {
		if p[i].kind == 'G' {
			return p[:i+1]
		}
	}
	return nil
}

// sysThing is an instruction that makes a channel ("chan"), cells ("cell") or
// a WaitGroup ("wg"), at one way to it.
type sysThing struct {
	kind string
	path sysPath
	cap  int
}

// sysRef is a thing that a handle can be. off is the number of the cell. sure
// says that the handle is the one that the last run of the instruction made:
// each variable on the way has one value.
type sysRef struct {
	thing *sysThing
	off   int
	sure  bool
}

// sysHandle is what a handle can be. any: each thing of its kind.
//
// parts are the elements of a list that the code makes with .nil and .snoc, as
// the channels of a server: a list does not change. For all other uses such a
// value is each thing.
type sysHandle struct {
	refs  []sysRef
	any   bool
	parts []sysHandle
}

// sysUse is an instruction that uses a thing, at one way to it.
type sysUse struct {
	path          sysPath
	h             sysHandle
	at            ast.Node
	value, ok     bool // a receive: the program uses this result
	write, atomic bool // a use of a cell
	// n is what a wgAdd adds, if it is known: a constant.
	n     int
	known bool
}

// sysCode is the code of a function for this search.
type sysCode struct {
	code  []sysTerm
	loops [][]sysStep       // the loops around each instruction, the outer one first
	defs  map[int][]sysTerm // the values of each variable; the head is "" for one that is not known
	made  map[int][]int     // the instructions that make a thing for a variable
	read  map[int]bool      // the variables that the function reads
}

// buffers says that the function makes a channel with a buffer.
func (c *sysCode) buffers() bool {
	return slices.ContainsFunc(c.code, func(x sysTerm) bool { return x.head == ".makeChan" && x.num(1) > 0 })
}

// sysEnv is a function at one way to it, with what its arguments are.
type sysEnv struct {
	*sysCode
	path   sysPath
	things map[int]*sysThing // by the instruction
	args   []sysHandle
}

// maxSysPaths is the largest number of ways to a function.
const maxSysPaths = 10000

type sysRecvFlow struct {
	fns    []*sysCode
	nodes  [][]ast.Node
	things []*sysThing
	envs   []*sysEnv
	recvs  []sysUse
	closes []sysUse
	sends  []sysUse
	dones  []sysUse // a wgAdd that is not an Add of a constant that is not negative
	cells  []sysUse
	adds   []sysUse
	waits  []sysUse
	// defaults are the channels of the cases of each select with a default case.
	defaults []sysUse
	paths    int
	// all: the search does not know each goroutine or each value, so each
	// handle can be each thing, and no go statement orders two uses.
	all bool
}

func (o *sysRecvFlow) function(sf *sysFunc) *sysCode {
	c := &sysCode{defs: map[int][]sysTerm{}, made: map[int][]int{}, read: map[int]bool{}}
	unknown := func(v int) { c.defs[v] = append(c.defs[v], sysTerm{}) }
	ends := map[int]int{} // the last instruction of the loop with this first one
	for i, lean := range sf.code {
		x := parseSysTerm(lean)
		c.code = append(c.code, x)
		back := func(target int) {
			if target <= i {
				ends[target] = max(ends[target], i)
			}
		}
		x.reads(func(v int) { c.read[v] = true })
		switch x.head {
		case ".assign":
			c.defs[x.num(0)] = append(c.defs[x.num(0)], x.args[1])
		case ".makeChan", ".alloc", ".makeWG":
			c.made[x.num(0)] = append(c.made[x.num(0)], i)
		case ".jmp":
			back(x.num(0))
		case ".jz":
			back(x.num(1))
		case ".recv":
			unknown(x.num(1))
			unknown(x.num(2))
		case ".select":
			for _, s := range x.args[0].args {
				if s.head == ".recv" {
					unknown(s.num(1))
					unknown(s.num(2))
				}
				back(s.num(len(s.args) - 1))
			}
			if d := x.args[1]; d.head == "some" {
				back(d.num(0))
			}
		case ".load", ".atomicAdd", ".cas", ".swap", ".makeMutex", ".makeRWMutex", ".makeCtx", ".ctxErr":
			unknown(x.num(0))
		case ".call":
			for i := range x.args[2].args {
				unknown(x.args[2].num(i))
			}
		case ".spawn", ".send", ".close", ".store", ".wgAdd", ".wgWait", ".lock", ".unlock", ".rwLock",
			".rwUnlock", ".rlock", ".runlock", ".cancel", ".panic", ".ret", ".halt":
		default:
			o.all = true // an instruction that this search does not know
		}
	}
	// The code can read a named result before it gives it a value.
	for i, res := 0, sf.sig().Results(); i < res.Len(); i++ {
		if v, ok := sf.locals[res.At(i)]; ok {
			c.defs[v] = append(c.defs[v], sysTerm{head: ".lit", args: []sysTerm{{head: "0"}}})
		}
	}
	for i := range c.code {
		var in []sysStep
		for lo, hi := range ends {
			if lo <= i && i <= hi {
				in = append(in, sysStep{'L', lo, hi})
			}
		}
		slices.SortFunc(in, func(a, b sysStep) int { return cmp.Or(cmp.Compare(a.lo, b.lo), cmp.Compare(b.hi, a.hi)) })
		c.loops = append(c.loops, in)
	}
	return c
}

// handle gives what an expression can be.
func (e *sysEnv) handle(x sysTerm, seen []int) sysHandle {
	switch x.head {
	case ".lit":
		return sysHandle{} // nil, or the closed channel of sysFunc.choice
	case ".sub":
		return sysHandle{} // the Done channel of a context, which has no buffer
	case ".add":
		if off := x.args[1]; off.head == ".lit" {
			h := e.handle(x.args[0], seen)
			h.refs = slices.Clone(h.refs)
			for i := range h.refs {
				h.refs[i].off += off.num(0)
			}
			return h
		}
	case ".nil":
		return sysHandle{any: true, parts: []sysHandle{}}
	case ".snoc":
		if l := e.handle(x.args[0], seen); l.parts != nil {
			return sysHandle{any: true, parts: append(slices.Clone(l.parts), e.handle(x.args[1], seen))}
		}
	case ".index":
		if i := x.args[1]; i.head == ".lit" {
			if l := e.handle(x.args[0], seen); i.num(0) >= 0 && i.num(0) < len(l.parts) {
				return l.parts[i.num(0)]
			}
		}
	case ".var":
		v := x.num(0)
		if slices.Contains(seen, v) {
			return sysHandle{} // the other values of the variable give it
		}
		seen = append(slices.Clone(seen), v)
		var out sysHandle
		n := len(e.defs[v]) + len(e.made[v])
		if v < len(e.args) {
			n++
			out.refs = slices.Clone(e.args[v].refs)
			out.any = e.args[v].any
			out.parts = e.args[v].parts
		}
		for _, i := range e.made[v] {
			out.refs = append(out.refs, sysRef{thing: e.things[i], sure: true})
		}
		for _, d := range e.defs[v] {
			h := e.handle(d, seen)
			out.refs = append(out.refs, h.refs...)
			out.any = out.any || h.any
			out.parts = h.parts
		}
		if n != 1 {
			out.parts = nil
			for i := range out.refs {
				out.refs[i].sure = false
			}
		}
		return out
	}
	return sysHandle{any: true}
}

// walk follows the function f from the way path to it. on are the functions
// on the way.
func (o *sysRecvFlow) walk(f int, path sysPath, args []sysHandle, on []int) {
	if o.paths++; o.paths > maxSysPaths {
		o.all = true
		return
	}
	e := &sysEnv{sysCode: o.fns[f], path: path, things: map[int]*sysThing{}, args: args}
	o.envs = append(o.envs, e)
	to := func(i int, kind byte) sysPath {
		return append(append(slices.Clone(path), e.loops[i]...), sysStep{kind, i, i})
	}
	for i, x := range e.code {
		kind := map[string]string{".makeChan": "chan", ".alloc": "cell", ".makeWG": "wg"}[x.head]
		if kind == "" {
			continue
		}
		th := &sysThing{kind: kind, path: to(i, 'I')}
		if kind == "chan" {
			th.cap = x.num(1)
		}
		e.things[i] = th
		o.things = append(o.things, th)
	}
	for i, x := range e.code {
		use := func(list *[]sysUse, h sysTerm, u sysUse) {
			u.path, u.h, u.at = to(i, 'I'), e.handle(h, nil), o.nodes[f][i]
			*list = append(*list, u)
		}
		recv := func(r sysTerm) {
			use(&o.recvs, r.args[0], sysUse{value: e.read[r.num(1)], ok: e.read[r.num(2)]})
		}
		switch x.head {
		case ".recv":
			recv(x)
		case ".select":
			for _, s := range x.args[0].args {
				if s.head == ".recv" {
					recv(s)
				} else {
					use(&o.sends, s.args[0], sysUse{})
				}
				if x.args[1].head == "some" {
					use(&o.defaults, s.args[0], sysUse{})
				}
			}
		case ".send":
			use(&o.sends, x.args[0], sysUse{})
		case ".close":
			use(&o.closes, x.args[0], sysUse{})
		case ".load":
			use(&o.cells, x.args[1], sysUse{atomic: x.args[2].head == "true"})
		case ".store":
			use(&o.cells, x.args[0], sysUse{write: true, atomic: x.args[2].head == "true"})
		case ".atomicAdd", ".cas", ".swap":
			use(&o.cells, x.args[1], sysUse{write: true, atomic: true})
		case ".wgAdd":
			// Done is not in a race with a Wait.
			u := sysUse{}
			if n := x.args[1]; n.head == ".lit" {
				u.n, u.known = n.num(0), true
			}
			if !u.known || u.n >= 0 {
				use(&o.adds, x.args[0], u)
			}
			if !u.known || u.n < 0 {
				use(&o.dones, x.args[0], u)
			}
		case ".wgWait":
			use(&o.waits, x.args[0], sysUse{})
		case ".call", ".spawn":
			g := x.num(0)
			if slices.Contains(on, g) {
				// A function that starts itself: no bound on the goroutines.
				o.all = true
				continue
			}
			var hs []sysHandle
			for _, a := range x.args[1].args {
				hs = append(hs, e.handle(a, nil))
			}
			step := byte('C')
			if x.head == ".spawn" {
				step = 'G'
			}
			o.walk(g, to(i, step), hs, append(slices.Clone(on), g))
		}
	}
}

// before says that the instruction at a always runs, and is over, before the
// one at b: b is after a, or in a goroutine that starts after a. made is the
// way to a thing that both use: a loop around it makes a new one each time.
func before(a, b, made sysPath) bool {
	c := commonPath(a, b)
	if len(c) == len(a) || len(c) == len(b) || c[len(commonPath(c, made)):].hasLoop() {
		return false
	}
	// A goroutine that a starts can run after the instructions that follow.
	return a.goroutine().within(c) && a[len(c)].hi < b[len(c)].lo
}

// within says that p is the start of q.
func (p sysPath) within(q sysPath) bool { return len(commonPath(p, q)) == len(p) }

// parallel says that two uses can be of one thing, in two goroutines that no
// go statement orders. want says which things count.
func (o *sysRecvFlow) parallel(a, b sysUse, kind string, want func(*sysThing) bool) bool {
	refs := func(h sysHandle) []sysRef {
		if !h.any && !o.all {
			return h.refs
		}
		var out []sysRef
		for _, th := range o.things {
			if th.kind == kind {
				out = append(out, sysRef{thing: th, off: -1})
			}
		}
		return out
	}
	for _, x := range refs(a.h) {
		for _, y := range refs(b.h) {
			if x.thing != y.thing || !want(x.thing) || x.off != y.off && x.off >= 0 && y.off >= 0 {
				continue
			}
			if o.all {
				return true
			}
			var made sysPath
			if x.sure && y.sure {
				made = x.thing.path
			}
			ga, gb := a.path.goroutine(), b.path.goroutine()
			if slices.Equal(ga, gb) {
				// Two goroutines of one go statement.
				if ga[len(commonPath(ga, made)):].hasLoop() {
					return true
				}
			} else if !before(a.path, b.path, made) && !before(b.path, a.path, made) {
				return true
			}
		}
	}
	return false
}

// sysRecvOrder rejects a program that can have a data race that the search
// does not see, because the result of a receive shows it. fns are the
// functions of the program; the first one is the entry.
func (t *translator) sysRecvOrder(fns []*sysFunc) {
	o := &sysRecvFlow{}
	for _, sf := range fns {
		o.fns = append(o.fns, o.function(sf))
		var at []ast.Node
		for _, p := range sf.at {
			at = append(at, &ast.Ident{NamePos: p})
		}
		o.nodes = append(o.nodes, at)
	}
	if !slices.ContainsFunc(o.fns, (*sysCode).buffers) {
		return
	}
	o.walk(0, nil, nil, []int{0})
	if o.paths > maxSysPaths {
		t.unsupported(fns[0].fd, "a concurrent program with a channel that has a buffer and with so many calls of functions in functions")
		return
	}
	any := func(*sysThing) bool { return true }
	race := func(as, bs []sysUse, kind string, conflict func(a, b sysUse) bool) bool {
		return slices.ContainsFunc(as, func(a sysUse) bool {
			return slices.ContainsFunc(bs, func(b sysUse) bool { return conflict(a, b) && o.parallel(a, b, kind, any) })
		})
	}
	cells := race(o.cells, o.cells, "cell", func(a, b sysUse) bool { return a.write && !(a.atomic && b.atomic) })
	wgs := race(o.adds, o.waits, "wg", func(a, b sysUse) bool { return true })
	closes := o.closeRace()
	if closes {
		t.sysHiddenClose(o)
	}
	var with, fix string
	issue := 1348
	switch {
	case cells && wgs:
		with = "shared memory, and with an Add and a Wait of a WaitGroup in two goroutines"
		fix = "share the memory with sync/atomic operations only and call Add before the go statement of the goroutine that calls Wait"
	case cells:
		with = "shared memory"
		fix = "share the memory with sync/atomic operations only"
	case wgs:
		with = "an Add and a Wait of a WaitGroup in two goroutines"
		fix = "call Add before the go statement of the goroutine that calls Wait"
	case closes:
		with = "a send and a close of one channel in two goroutines, with no order that go2lean knows"
		fix = closeOrderFix
		issue = 1378
	default:
		return
	}
	closed := func(th *sysThing) bool {
		return slices.ContainsFunc(o.closes, func(c sysUse) bool {
			return c.h.any || o.all || slices.ContainsFunc(c.h.refs, func(r sysRef) bool { return r.thing == th })
		})
	}
	known := func(u sysUse) sysUse {
		u.h.any = false
		return u
	}
	var seen []ast.Node
	for _, r := range o.recvs {
		shows := func(th *sysThing) bool { return th.cap > 0 && (r.value || r.ok && closed(th)) }
		if slices.Contains(seen, r.at) || !slices.ContainsFunc(o.recvs, func(q sysUse) bool { return o.parallel(r, q, "chan", shows) }) {
			continue
		}
		seen = append(seen, r.at)
		other := "the channel has a buffer, and another goroutine receives from it too"
		one := "receive from it in one goroutine only"
		if !slices.ContainsFunc(o.recvs, func(q sysUse) bool { return o.parallel(known(r), known(q), "chan", shows) }) {
			// One of the two channels can be each channel.
			other = "the channel can have a buffer, and another goroutine can receive from it too (this channel or the other one comes from a field, a slice, a map or a result of a function, so go2lean takes it as each channel with a buffer in the program)"
			one = "receive from the variable that make gives, or from a parameter that gets it, and not from the field, in one goroutine only"
		}
		t.unsupportedFix(r.at, "the result of a receive from a buffered channel that another goroutine receives from too, in a concurrent program with "+with,
			"the result of this receive (its value, its ok, or the end of a range), in a concurrent program with "+with+": "+other+". The result can show that the other goroutine has received before, and Go does not order the two receives, so there can be a data race that go2lean does not see",
			"Use a channel with no buffer, or "+one+", or do not use the result, or "+fix+". See "+IssueURL(issue))
	}
}
