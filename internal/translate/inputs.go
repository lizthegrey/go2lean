package translate

import (
	"go/ast"
	"go/types"
	"maps"
)

// Inputs (issue #138). An input is a call whose result Go can change from
// one call to the next with the same arguments: the clock (time.Now,
// time.Since, time.Until), a file (os.Open, os.ReadFile, os.Stat, f.Close,
// …) and a reader of the system (r.Read, io.ReadAll of an io.Reader). GoM
// has no state, so the model of an input was a function of its arguments,
// and a proof could equate two calls. Now the model of an input runs in
// GoIO, which is StateT World GoM (lean/Go2Lean/Monad.lean): each call has
// a new tick of the world, and its value is an opaque function of the tick,
// so a proof cannot equate two calls.
//
// A function of the package that calls an input, or a function that does,
// runs in GoIO too (findInputs). Its contract holds for each world at the
// call. A function literal, an init function and the value of a
// package-level variable cannot read an input (their Lean terms are GoM),
// and neither can a method that a call through an interface or an error
// type uses: the translator rejects them (needIO).
//
// An operation on an atomic or a sync.Map behind a pointer or in a slice is
// an input too (issue #70): another goroutine can change the value. So is
// a Lock or an RLock of a mutex in a struct that another goroutine can reach
// (issue #147): the struct is new after it (lockHavoc). An acquire on an
// atomic in such a struct makes the struct new too (atomicHavoc, issue #152).
//
// The comparison of a slice with nil is an input where an empty slice can be
// nil or not (issue #948, slicenil.go): the model does not have the difference.
//
// The order of a loop over a map is an input too (issue #1578): Go gives each run
// of the loop an order of its own, so the model reads it one time for each run
// (GoMap.rangeSlice), and a proof cannot equate the orders of two runs. So are the
// calls that go over a map in its order (mapOrderCall). slices.Sorted of the keys
// or the values of a map gives the same for each order, with a proof in
// lean/Go2Lean/MapsSeq.lean, so it is not an input.
//
// The environment, the flags, os.Args, runtime.NumCPU and runtime.Version are
// not inputs: they have one value for the run (docs/trust.md).

// inputCall tells if c is a call of an input model.
func (t *translator) inputCall(c *ast.CallExpr) bool {
	if op := t.stateOpOf(c); op != nil {
		// r.Read(p) on an io.Reader or an *os.File; a buffer or a
		// strings.Reader is a value of the program. b.WriteTo(w) and
		// io.Copy(w, &b) write to an opaque writer, whose count and error
		// the model does not know (issue #210). An atomic or a sync.Map
		// that another goroutine can reach (sharedSync).
		// b.Grow(n) of a bytes.Buffer: whether it moves the unread bytes
		// depends on the capacity, which the model does not have, so each
		// Grow takes a fresh tick (Std.bufferGrowIO, issue #482).
		return op.typ == "Reader" || op.method == "WriteTo" || (op.typ == "Buffer" && op.method == "Grow") || t.sharedSync(op)
	}
	if place, _ := t.lockHavoc(c); place != nil {
		// A Lock of a mutex in a struct that another goroutine can reach.
		return true
	}
	fn := t.callee(c)
	if fn == nil || fn.Pkg() == nil {
		return false
	}
	sig := fn.Type().(*types.Signature)
	if sig.Recv() == nil {
		switch fn.Pkg().Path() + "." + fn.Name() {
		case "sync.poolGet", "sync.poolTable", "time.Now", "time.Since", "time.Until",
			"os.Open", "os.Create", "os.OpenFile", "os.ReadFile", "os.WriteFile", "os.Stat",
			"os.Chdir", "os.Remove", "os.Mkdir", "os.MkdirAll", "os.Getwd", "path/filepath.Abs", "os.Getuid", "os.Getgid", "net.Interfaces",
			"path/filepath.Glob", "os/exec.LookPath", "runtime/debug.Stack", "runtime.Callers", "runtime.FuncForPC", "os.Chmod", "os.RemoveAll", "os.MkdirTemp":
			return true
		case "fmt.Fprintf", "fmt.Fprint", "fmt.Fprintln", "io.WriteString", "io.Copy", "log.Flags", "log.Prefix", "log.Writer", "flag.NFlag", "flag.PrintDefaults",
			"log.Print", "log.Println", "log.Printf", "log.Fatal", "log.Fatalln", "log.Fatalf",
			"log.Panic", "log.Panicln", "log.Panicf":
			// A call on an opaque writer (a buffer or a builder is a value:
			// stateOpOf above). It can panic, and its count and error are new
			// for each call (WriterResults.lean, issue #462).
			return true
		case "math.Float64bits", "math.Float32bits", "math.Signbit", "math.Copysign":
			// Lean has one NaN: the sign and the payload that Go keeps are
			// opaque and depend on the tick, so two observations of a NaN
			// are not equal (issue #337).
			return true
		case "maps.EqualFunc", "maps.DeleteFunc", "slices.Collect", "slices.SortedFunc", "slices.SortedStableFunc":
			return t.mapOrderCall(c)
		case "fmt.Sprintf", "fmt.Sprintln":
			return t.printsAnyText(c)
		case "io.ReadAll":
			// A new buffer or reader (io.ReadAll(strings.NewReader(s))) is a value.
			if len(c.Args) == 1 && t.freshReader(c.Args[0]) {
				if _, _, _, ok := t.concreteReader(c.Args[0]); ok {
					return false
				}
			}
			return true
		}
		return false
	}
	path, name, _ := sysNamed(sig.Recv().Type())
	switch path + "." + name + "." + fn.Name() {
	case "os.File.Close", "os.File.Sync",
		"log.Logger.Flags", "log.Logger.Prefix", "log.Logger.Writer",
		"log.Logger.Print", "log.Logger.Println", "log.Logger.Printf", "log.Logger.Fatal", "log.Logger.Fatalln",
		"log.Logger.Fatalf", "log.Logger.Panic", "log.Logger.Panicln", "log.Logger.Panicf",
		"io.Writer.Write", "os.File.Write", "os.File.WriteString", "io.StringWriter.WriteString":
		return true
	}
	return false
}

// mapOrderCall tells if the call c of the standard library goes over a map in an
// order that its result, or the function that it calls, can show.
func (t *translator) mapOrderCall(c *ast.CallExpr) bool {
	fn := t.callee(c)
	if fn == nil || fn.Pkg() == nil {
		return false
	}
	switch fn.Pkg().Path() + "." + fn.Name() {
	case "maps.EqualFunc", "maps.DeleteFunc":
		return true
	case "slices.Collect", "slices.SortedFunc", "slices.SortedStableFunc":
		if len(c.Args) == 0 {
			return false
		}
		in, ok := ast.Unparen(c.Args[0]).(*ast.CallExpr)
		if !ok {
			return false
		}
		from := t.callee(in)
		return from != nil && from.Pkg() != nil && from.Pkg().Path() == "maps"
	}
	return false
}

// rangesMap tells if n is a loop over a map.
func (t *translator) rangesMap(n *ast.RangeStmt) bool {
	_, ok := t.typeOf(n.X).Underlying().(*types.Map)
	return ok
}

// findInputs finds the functions of the package that read an input, directly
// or through a call of a function of the program: they run in GoIO. A call
// in a function literal does not count (needIO rejects it).
//
// findHeap calls it again with the functions of unseenInputs: they need
// stateUses.
func (t *translator) findInputs(funcs []*ast.FuncDecl, seen map[*types.Func]bool) {
	t.inputs = map[*types.Func]bool{}
	maps.Copy(t.inputs, seen)
	for changed := true; changed; {
		changed = false
		for _, fd := range funcs {
			fn := t.funcObj(fd)
			if t.inputs[fn] || fd.Body == nil {
				continue
			}
			found, trusted := false, docHas(fd.Doc, "//lean:trusted")
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				if found {
					return false
				}
				switch n := n.(type) {
				case *ast.FuncLit:
					return false
				case *ast.BinaryExpr:
					found = t.inputCompare(n)
				case *ast.RangeStmt:
					// The order of a map in a trusted body: unseenInputs.
					found = !trusted && t.rangesMap(n)
				case *ast.CallExpr:
					if t.inputCall(n) && !(trusted && t.mapOrderCall(n)) {
						found = true
					} else if callee := t.calledFunc(n); callee != nil && t.isInputFunc(callee) {
						found = true
					}
				}
				return !found
			})
			if found {
				t.inputs[fn] = true
				changed = true
			}
		}
	}
}

// isInputFunc tells if a function of the program runs in GoIO.
func (t *translator) isInputFunc(fn *types.Func) bool {
	fn = fn.Origin()
	switch {
	case fn.Pkg() == t.pkg:
		return t.inputs[fn]
	case t.isDep(fn.Pkg()):
		t.depInOut(fn) // analyses the package
		if t.opts.depInputs[fn.Pkg().Path()][funcKey(fn)] {
			return true
		}
		return t.stateUses != nil && t.depModelOf(fn).inputs[funcKey(fn)] // unseenInputs
	}
	return false
}

// noIO tells where the code is if it cannot read an input, or gives "".
func (f *funcCtx) noIO() string {
	switch {
	case f.io && !f.orderOnly:
		return ""
	case f.lit != nil:
		return "in a function literal"
	case f.fd == nil:
		return "in the value of a package-level variable"
	case f.fd.Recv == nil && f.fd.Name.Name == "init":
		return "in an init function"
	}
	return "here"
}

// noOrder tells where the code is if it cannot read the order of a map, or gives
// "". An init function can read it, and no other input (initReadsOrder).
func (f *funcCtx) noOrder() string {
	if f.io {
		return ""
	}
	return f.noIO()
}

// initReadsOrder tells if the init function fd reads the order of a map. It runs
// in GoIO then, and GoIO.runInit gives the init functions of the package their
// world. They can call no function of the package (initUses).
func (t *translator) initReadsOrder(fd *ast.FuncDecl) (reads bool) {
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.RangeStmt:
			reads = reads || t.rangesMap(n)
		case *ast.CallExpr:
			reads = reads || t.mapOrderCall(n)
		}
		return true
	})
	return reads
}

// mapOrderReason ends the error of a use of the order of a map where the model
// cannot read an input.
const mapOrderReason = "Go gives each run an order of its own, which is an input of the model, and the model reads an input only in a function or a method that it calls directly (issue #1578). Go over the sorted keys (slices.Sorted(maps.Keys(m))), or move the loop to a function"

// needIO checks that the call c of an input, or of a function that reads
// one, is in the body of a function that runs in GoIO.
func (f *funcCtx) needIO(c *ast.CallExpr) {
	if f.t.mapOrderCall(c) {
		where := f.noOrder()
		if where == "" {
			return
		}
		f.t.unsupported(c, "a call of "+f.t.callName(c)+" over a map "+where+": "+mapOrderReason)
		return
	}
	where := f.noIO()
	if where == "" {
		return
	}
	what := "a call that reads an input (the clock, a file, a reader or the order of a map: " + f.t.callName(c) + ")"
	if place, _ := f.t.lockHavoc(c); place != nil {
		what = "a Lock of a mutex that another goroutine can reach (it makes the struct that holds the mutex unknown, an input)"
	} else if op := f.t.stateOpOf(c); op != nil && (op.typ == "Atomic" || op.typ == "SyncMap") {
		what = "the operation " + op.method + " of an atomic or a sync.Map that another goroutine can reach (it gives a value, or makes the struct that holds the atomic unknown, an input)"
	}
	f.t.unsupported(c, what+" "+where+
		": the model reads an input only in a function or a method that it calls directly (issue #138)")
}
