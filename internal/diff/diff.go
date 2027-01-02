// Package diff is the differential test: it runs the Go functions of a
// package and their Lean models on the same inputs, and compares the results.
//
// A proof is about the Lean model. If the model does not do what the Go code
// does, the proof is about a different program. The translator and the
// Go2Lean library are not proved, so this test checks them.
//
// The Go side is a test file that `go test -overlay` adds to the package, so
// the package directory does not change. The Lean side is a file with the
// generated model and a main function, run with `lake env lean --run`.
package diff

import (
	"bytes"
	"encoding/json"
	"fmt"
	"go/types"
	"io"
	"maps"
	"math"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"sort"
	"strconv"
	"strings"
	"sync"

	"github.com/kitproj/go2lean/internal/translate"
)

// Options control the test.
type Options struct {
	LeanDir string // the Lean project, with the Go2Lean library built
	Cases   int    // inputs for each function
	Runs    int    // runs of each concurrent program (systems.go): 0 for 200, less for none
	Seed    int64
	Defect  string // passed to the translator; only for tests
	// RequireTargetGo makes Run fail, before it runs anything, if the models
	// of the package depend on the Unicode tables and the go command has
	// another Unicode version than the models (translate.TargetUnicode).
	RequireTargetGo bool
}

// Mismatch is a call where Go and Lean give different results.
type Mismatch struct {
	Call string
	Go   string
	Lean string
}

// Report is the result of a test of one package.
type Report struct {
	Calls int
	// Systems are the concurrent programs (//lean:system); see systems.go.
	Systems []SystemReport
	Skipped []string // functions with types that the test cannot make inputs for
	// SkipReasons say why, for the functions whose pointers to //lean:heap
	// types the test cannot make (issue #327), by function.
	SkipReasons map[string]string
	Mismatches  []Mismatch
	// Unknown are the calls with a different result, whose model reached a
	// value that it does not know (an opaque value): not mismatches. See
	// opaque.go.
	Unknown []Unknown
	// Failed are the //diff:holds properties of a function that Go's result
	// does not satisfy.
	Failed []Mismatch
	// Coverage is what the test did for each model of the library.
	Coverage map[string]*Coverage
	// Unicode are the models of the package that depend on the Unicode
	// tables, and Toolchain is the Go that ran the real code. If the Unicode
	// versions differ, a difference may come from that (#469, #470).
	Unicode   []string
	Toolchain translate.Toolchain

	// restart are the calls after which the state of the package started again,
	// for compare. It sets unknownState, the calls that left a value in the
	// state that the model does not know, and afterUnknown, if a later call has
	// another result than Go's (issue #866).
	restart, unknownState []int
	afterUnknown          bool
}

// Run tests the package in dir.
func Run(dir string, opts Options) (*Report, error) {
	if opts.Cases == 0 {
		opts.Cases = 40
	}
	res, err := translate.Dir(dir, translate.Options{Defect: opts.Defect})
	if err != nil {
		return nil, err
	}
	rep := &Report{Unicode: res.Unicode}
	if len(res.Unicode) > 0 {
		rep.Toolchain = translate.FindToolchain(dir)
		if opts.RequireTargetGo && rep.UnicodeMismatch() {
			return nil, fmt.Errorf("the models %s depend on the Unicode tables, which are Unicode %s (Go %s), and the go command is %s: run it with Go %s, or without -require-target-go to compare with this Go and read the warning",
				strings.Join(res.Unicode, ", "), translate.TargetUnicode, translate.TargetGo, rep.Toolchain.Describe(), translate.TargetGo)
		}
	}
	if rep.Systems, err = runSystems(dir, res, opts); err != nil {
		return nil, err
	}
	// The Go and the Lean sources name the types relative to testPkg:
	// make them under testPkgMu, then run them both at once without it.
	testPkgMu.Lock()
	unlocked := false
	unlock := func() {
		if !unlocked {
			unlocked = true
			testPkgMu.Unlock()
		}
	}
	defer unlock()
	calls, skipped, reasons := makeCalls(res, opts, "")
	rep.Skipped = skipped
	rep.SkipReasons = reasons
	if len(calls) == 0 {
		return rep, nil
	}

	// Go.
	holds := readHolds(dir)
	goSrc := goTestSource(res, calls, holds)

	// Lean.
	var lean strings.Builder
	gen := res.Gen
	// The model, without its end, then the printing and main in the namespace.
	end := "end " + res.Namespace
	// A closed term (a call with literal arguments, in the harness or in the
	// model, such as math.Erf(0.5)) is evaluated once and not at its call:
	// its placeholders would not belong to the call (see opaque.go). The
	// option comes before the model, so that the definitions of this
	// package keep their stand-ins at each call too (#660), and the models
	// of the packages that it imports are in the harness for the same
	// reason (#761). A function that uses none of its parameters is still
	// computed once (ignoresParams in opaque.go).
	model, deps, err := harnessModel(opts.LeanDir, strings.TrimSuffix(strings.TrimSpace(gen), end))
	if err != nil {
		return nil, err
	}
	lean.WriteString(model)
	lean.WriteString("\n")
	lean.WriteString(leanStateShow)
	lean.WriteString(leanResult)
	if len(res.Any) > 0 {
		lean.WriteString(leanShowAny)
	}
	lean.WriteString(leanShowInstances(res, calledFuncs(calls)))
	// The calls with pointers to marked types are actions of HeapM: they make
	// the nodes, call the function and print the nodes it reaches (#327).
	lean.WriteString(leanLits)
	lean.WriteString(leanHeapHelpers(res))
	for i, c := range calls {
		if c.scn != nil {
			lean.WriteString(runLit(leanHeapAct(res, fmt.Sprintf("diffAct%d'", i), c)))
		}
	}
	writeLeanCalls(&lean, res, calls)
	fmt.Fprintf(&lean, "\n%s\n\ndef main : IO Unit := %s.diffMain'\n", end, res.Namespace)
	if os.Getenv("GO2LEAN_DIFF_KEEP") != "" {
		_ = os.WriteFile(os.Getenv("GO2LEAN_DIFF_KEEP"), []byte(lean.String()), 0o644)
	}
	unlock()
	mayBlock := slices.ContainsFunc(calls, func(c call) bool { return c.fn.MayBlock })
	// run runs both sides. The calls of restart start the state of the package
	// again after them.
	run := func(restart []int) error {
		var goOut map[int]string
		var goFails map[int][]string
		var goErr error
		var wg sync.WaitGroup
		wg.Add(1)
		src := goSrc + goRestart(restart)
		runGo := func() {
			defer wg.Done()
			goOut, goFails, goErr = runGoFails(dir, src, nil)
		}
		if !mayBlock {
			go runGo()
		}
		leanOut, leanStderr, leanErr := runLean(opts.LeanDir, leanRestart(lean.String(), restart))
		if mayBlock {
			// Go can loop without end where the model stops at its bound, so
			// it does not run those calls.
			src += goSkip(leanOut)
			runGo()
		}
		wg.Wait()
		if goErr != nil {
			return hiddenBuiltins(res.Package, goErr)
		}
		if leanErr != nil {
			return leanErr
		}
		phs, inputs := placeholdersByCall(leanStderr, len(calls))
		rep.restart = restart
		rep.compare(opts.LeanDir, res, deps, calls, goOut, leanOut, goFails, phs, inputs)
		return nil
	}
	if err := run(nil); err != nil {
		return nil, err
	}
	if rep.afterUnknown {
		// A call stored what the model does not know in the state of the
		// package, and the results of later calls differ for that (issue #866).
		// Run the calls again, with a new state after each call like that, so
		// that the later calls have a result to compare. The report keeps the
		// calls that differed: nothing tells if the model wrote the rest of
		// the state as Go did.
		restart, first, failed := rep.unknownState, rep.Mismatches, rep.Failed
		var late []Unknown
		for _, u := range rep.Unknown {
			if u.afterState {
				late = append(late, u)
			}
		}
		rep.Calls, rep.Mismatches, rep.Unknown, rep.Failed, rep.Coverage = 0, nil, nil, nil, nil
		if err := run(restart); err != nil {
			return nil, err
		}
		rep.Unknown = append(rep.Unknown, late...)
		// The differences of the first run are true ones, and the calls that run
		// again can have another state, which does not show them.
		for _, m := range first {
			if !slices.ContainsFunc(rep.Mismatches, func(n Mismatch) bool { return n.Call == m.Call }) {
				rep.Mismatches = append(rep.Mismatches, m)
			}
		}
		for _, m := range failed {
			if !slices.Contains(rep.Failed, m) {
				rep.Failed = append(rep.Failed, m)
			}
		}
	}
	return rep, nil
}

// A call is one call of the test: a function and its arguments.
type call struct {
	fn   translate.Func
	args []value
	// scn is the initial heap of a call with pointers to marked types in
	// its parameters or results: its nodes, which may be none. It is nil
	// for the other calls.
	scn *heapScenario
}

// makeCalls sets testPkg (call it with testPkgMu held, and make the sources
// before you unlock) and makes the calls of the test: opts.Cases inputs for each function
// (only for the function named only, if it is not ""). It gives the
// functions that have no calls too.
func makeCalls(res *translate.Result, opts Options, only string) (calls []call, skipped []string, reasons map[string]string) {
	reasons = map[string]string{}
	rng := rand.New(rand.NewSource(opts.Seed))
	setTestPkg(res)
	var anyCases []translate.AnyCase
	for _, c := range res.Any {
		// Only the types that the test can make: a struct with a pointer
		// field has no inputs, and one with no Lean name has no literal.
		if leanPrints(c.Type) && goMakes(c.Type) {
			anyCases = append(anyCases, c)
		}
	}
	for _, fn := range res.Funcs {
		if only != "" && fn.Name != only {
			continue
		}
		if fn.Lifted != "" {
			// A function made from a function literal (closurelift.go): the
			// Go package has no such name. The calls of the function around
			// the literal test it.
			skipped = append(skipped, fn.Name)
			reasons[fn.Name] = "it is a function literal in " + fn.Lifted
			continue
		}
		if fn.NilCopy != "" {
			// The same for the copy of a function for calls with nil (nilcallback.go).
			skipped = append(skipped, fn.Name)
			reasons[fn.Name] = "it is " + fn.NilCopy + " for calls with a nil callback"
			continue
		}
		params := allParams(fn.Obj.Type().(*types.Signature))
		ok := true
		for _, p := range params {
			if !supportedIn(p.Type(), true) && !heapPtrOK(p.Type()) {
				ok = false
			}
		}
		sig := fn.Obj.Type().(*types.Signature)
		if sig.TypeParams().Len() > 0 {
			ok = false // func F[T any](n int): Go cannot infer T in F(1) (issue #1714)
		}
		for i := 0; i < sig.Results().Len(); i++ {
			// A float result is printed by its bits: only as a result of its
			// own, not inside a slice or a struct, which fmt prints in decimal.
			rt := sig.Results().At(i).Type()
			if !supported(rt) && !isFloatType(rt) && !heapPtrOK(rt) {
				ok = false
			}
		}
		for _, i := range fn.InOut {
			if i < len(params) && !supported(params[i].Type()) {
				ok = false
			}
		}
		if !ok || fn.Trusted {
			skipped = append(skipped, fn.Name)
			if why := skipReason(fn); why != "" {
				reasons[fn.Name] = "the test cannot make a heap for its pointers: " + why
			}
			if why := omittedWhy(fn); why != "" {
				reasons[fn.Name] = why
			}
			continue
		}
		if printsNoErrorText(fn) {
			skipped = append(skipped, fn.Name)
			reasons[fn.Name] = "it gives a value of an error type that the model leaves out as an error, so the model has no text for it"
			continue
		}
		if why := depTypeWhy(fn); why != "" {
			skipped = append(skipped, fn.Name)
			reasons[fn.Name] = why
			continue
		}
		_, _, heap := heapPtrs(fn)
		for k := 0; k < opts.Cases; k++ {
			g := &gen{rng: rng, small: fn.HasLoop || fn.Recurses, tiny: fn.Recurses, edge: k, anyCases: anyCases}
			var args []value
			for _, p := range params {
				args = append(args, g.value(p.Type()))
			}
			c := call{fn: fn, args: args}
			if heap {
				// The nodes that the pointers reach, the same in Go and in
				// the model (issue #327).
				if g.scn == nil {
					g.scn = &heapScenario{}
				}
				g.scn.showArgs(args)
				c.scn = g.scn
			}
			calls = append(calls, c)
		}
	}
	if res.State {
		// Package-level variables that change (issue #134): the calls of
		// the functions mix, so that one reads what another wrote.
		rng.Shuffle(len(calls), func(i, j int) { calls[i], calls[j] = calls[j], calls[i] })
	}
	return calls, skipped, reasons
}

// goTestSource gives the test file of the Go side: it runs the calls and
// prints the result of each.
func goTestSource(res *translate.Result, calls []call, holds map[string][]string) string {
	var goTest strings.Builder
	debug, maxStack := "", ""
	if slices.ContainsFunc(res.Funcs, func(fn translate.Func) bool { return fn.Recurses }) {
		// A recursion that does not end is a fatal stack overflow in Go: at
		// 128 MB, not at the 1 GB of the default, which takes seconds. The
		// inputs of a recursive function are small.
		debug = "\t\"runtime/debug\"\n"
		maxStack = "func init() { debug.SetMaxStack(1 << 27) }\n\n"
	}
	fmt.Fprintf(&goTest, "package %s\n\nimport (\n\t\"bufio\"\n\t\"bytes\"\n\t\"errors\"\n\t\"fmt\"\n\t\"math\"\n\t\"os\"\n\t\"os/exec\"\n\t\"reflect\"\n"+debug+"\t\"strconv\"\n\t\"strings\"\n\t\"testing\"\n\t\"time\"\n)\n\n", res.Package.Name())
	body := goTestBody(res, calls, holds)
	goTest.WriteString(goDepImports(body))
	goTest.WriteString(maxStack)
	goTest.WriteString(body)
	return goTest.String()
}

// goTestBody is goTestSource without the package clause and the imports.
func goTestBody(res *translate.Result, calls []call, holds map[string][]string) string {
	var goTest strings.Builder
	goTest.WriteString(goHelpers)
	goTest.WriteString(goChildHelpers)
	goTest.WriteString(goShowHelper)
	goTest.WriteString(goPlain(res))
	goTest.WriteString(goHeapHelpers(res))
	// With package-level variables that change (issue #134), a panic ends
	// the program in the model: the next call runs in a new process, from
	// the state at the start, and the Lean side starts from {} again.
	fmt.Fprintf(&goTest, "var go2leanReset = %v\n\n", res.State)
	goTest.WriteString("func TestGo2LeanDiff(t *testing.T) {\n\tgo2leanMain(t, []func() string{\n")
	for i, c := range calls {
		fmt.Fprintf(&goTest, "\t\t// %d\n\t\tfunc() string {\n%s\t\t},\n", i, goCall(c.fn, c.args, holds[c.fn.Name], c.scn))
	}
	goTest.WriteString("\t})\n}\n")
	for i, c := range calls {
		if c.fn.MayBlock {
			fmt.Fprintf(&goTest, "\nfunc init() { go2leanName[%d] = %q }\n", i, c.fn.Name)
		}
	}
	return goTest.String()
}

// notRun is the Go result of a call that did not run (goChildHelpers), and
// blocked is that of the model for a loop that reached its bound.
const notRun, blocked = "not run", "blocked"

// goShortHang is for GoResults, which has no model to say which calls loop
// without end: each call runs, for a second at most, so that a mutant that
// returns where the function does not is another function, and the reverse.
const goShortHang = "\nfunc init() { go2leanHang, go2leanHangs = time.Second, 1<<30 }\n"

// goSkip is the Go code that skips the calls that the model stopped.
func goSkip(leanOut map[int]string) string {
	var b strings.Builder
	for _, i := range slices.Sorted(maps.Keys(leanOut)) {
		if leanOut[i] == blocked {
			fmt.Fprintf(&b, "\nfunc init() { go2leanSkip[%d] = true }\n", i)
		}
	}
	return b.String()
}

// hiddenBuiltins adds the names of Go that the package declares again to the error of the Go
// test: the test is a file of the package, and can need the one of Go (issue #868).
func hiddenBuiltins(pkg *types.Package, err error) error {
	var names []string
	for _, n := range types.Universe.Names() {
		if pkg.Scope().Lookup(n) != nil {
			names = append(names, n)
		}
	}
	if len(names) == 0 {
		return err
	}
	return fmt.Errorf("the package declares %s, and the Go test, which is a file of the package, can need the one of Go: give it another name\n%w", strings.Join(names, ", "), err)
}

// goRestart is the Go code that runs the calls after each call of restart in a
// new process, as after a panic.
func goRestart(restart []int) string {
	var b strings.Builder
	for _, i := range restart {
		fmt.Fprintf(&b, "\nfunc init() { go2leanRestart[%d] = true }\n", i)
	}
	return b.String()
}

// noRestart is the line of the harness that leanRestart changes.
const noRestart = "def diffRestart' : _root_.List _root_.Nat := []\n"

// leanRestart is goRestart for the Lean side: the harness src, with the state
// of the package new after each call of restart.
func leanRestart(src string, restart []int) string {
	var is []string
	for _, i := range restart {
		is = append(is, strconv.Itoa(i))
	}
	return strings.Replace(src, noRestart, strings.Replace(noRestart, "[]", "["+strings.Join(is, ", ")+"]", 1), 1)
}

// GoResults runs the function fn of the package in dir in Go, on the inputs
// that Run makes for it, and gives the result of each call. res is the
// translation of the package. The files of replace (by path) take the place
// of the files of the package, with -overlay: the directory does not change.
// The result is nil if the test cannot make inputs for fn. go2lean mutate
// uses it to tell if a mutant of fn does what fn does.
func GoResults(dir string, res *translate.Result, fn string, opts Options, replace map[string][]byte) ([]string, error) {
	if opts.Cases == 0 {
		opts.Cases = 40
	}
	testPkgMu.Lock()
	calls, _, _ := makeCalls(res, opts, fn)
	src := ""
	if len(calls) > 0 {
		src = goTestSource(res, calls, nil)
		if calls[0].fn.MayBlock {
			src += goShortHang
		}
	}
	testPkgMu.Unlock()
	if len(calls) == 0 {
		return nil, nil
	}
	m, err := runGo(dir, src, replace)
	if err != nil {
		return nil, err
	}
	out := make([]string, len(calls))
	for i := range calls {
		g, ok := m[i]
		if !ok {
			g = "<no result>"
		}
		out[i] = g
	}
	return out, nil
}

// unknownText is how the Lean side prints text that the model does not
// know (Go2Lean.unknownText: the text of fmt.Errorf, and strconv.Quote in a
// strconv error). It matches any text on the Go side.
const unknownText = `\x00?\x00`

// same tells if the Go result g agrees with the Lean result l.
func same(g, l string) bool {
	if !strings.Contains(l, unknownText) {
		return g == l
	}
	parts := strings.Split(l, unknownText)
	for i, p := range parts {
		parts[i] = regexp.QuoteMeta(p)
	}
	re, err := regexp.Compile("^" + strings.Join(parts, ".*") + "$")
	return err == nil && re.MatchString(g)
}

func allParams(sig *types.Signature) []*types.Var {
	var ps []*types.Var
	if sig.Recv() != nil {
		ps = append(ps, sig.Recv())
	}
	for i := 0; i < sig.Params().Len(); i++ {
		ps = append(ps, sig.Params().At(i))
	}
	return ps
}

// supported tells if the test can make inputs of a type and print it.
func supported(t types.Type) bool { return supportedIn(t, false) }

// isFloatType tells if t is float32 or float64, or a named type of them.
func isFloatType(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsFloat != 0
}

// supportedIn is supported, and floats too if floats is true: an input can
// have floats anywhere, but a result prints them in decimal.
func supportedIn(t types.Type, floats bool) bool { return supportedPtr(t, floats, false) }

// supportedPtr is supportedIn; with ptrs, a pointer to a struct that the
// model owns (not a //lean:heap node) is a value too: nil or &T{...}, an
// Option in the model. Only refute makes them.
//
// A type that contains itself (type T struct{ Kids []T }, or two types that
// contain each other) is not supported: the inputs are made without a bound
// on their depth, and the walk of the type would not end. A named type is
// recursive if it is met again on the path from the root to it; the same type
// in two fields is not.
func supportedPtr(t types.Type, floats, ptrs bool) bool {
	return supportedPath(t, floats, ptrs, nil)
}

// supportedPath is supportedPtr, with the named types on the path to t.
func supportedPath(t types.Type, floats, ptrs bool, path []types.Type) bool {
	if stateKind(t) != "" {
		return true
	}
	if n, ok := types.Unalias(t).(*types.Named); ok {
		for _, p := range path {
			if types.Identical(p, n) {
				return false // a recursive type
			}
		}
		path = append(path[:len(path):len(path)], n)
	}
	supported := func(t types.Type) bool { return supportedPath(t, floats, ptrs, path) }
	if n, ok := types.Unalias(t).(*types.Named); ok && n.Obj().Pkg() != nil {
		switch n.Obj().Pkg().Path() {
		case "sync", "sync/atomic":
			return false // a struct with fields that a literal cannot set
		}
	}
	switch u := t.Underlying().(type) {
	case *types.Pointer:
		if _, ok := u.Elem().Underlying().(*types.Struct); ptrs && ok && translate.HeapPtrElem(t) == nil {
			return supportedPath(u.Elem(), floats, false, path) || isOwnedSelf(u.Elem())
		}
		return false
	case *types.Basic:
		if floats && u.Info()&types.IsFloat != 0 {
			return true
		}
		return u.Info()&(types.IsInteger|types.IsBoolean|types.IsString) != 0
	case *types.Map:
		kb, ok := u.Key().Underlying().(*types.Basic)
		return ok && kb.Info()&(types.IsInteger|types.IsString) != 0 && supported(u.Elem())
	case *types.Interface:
		return isError(t) || isAny(t)
	case *types.Slice:
		return supported(u.Elem())
	case *types.Array:
		return supported(u.Elem())
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if !supported(u.Field(i).Type()) {
				return false
			}
		}
		return true
	}
	return false
}

// isOwnedSelf says that a struct with a pointer to itself (a list node) is
// a value: its other fields are read one by one.
func isOwnedSelf(t types.Type) bool {
	st, ok := t.Underlying().(*types.Struct)
	if !ok {
		return false
	}
	for i := 0; i < st.NumFields(); i++ {
		ft := st.Field(i).Type()
		if p, ok := ft.Underlying().(*types.Pointer); ok && types.Identical(p.Elem(), t) {
			continue
		}
		if !supportedPtr(ft, true, false) {
			return false
		}
	}
	return true
}

// value is an input, as a Go literal and as a Lean literal.
type value struct {
	goLit, leanLit, show string
	// plain is how a person writes a float (refute prints it in the call);
	// show is its bits, which the two sides of run-diff compare.
	plain string
	// ptr: the value is a pointer to a node of a marked type, and cell is
	// the node of the initial heap that it points to, or -1 for nil (see
	// heapinputs.go).
	ptr  bool
	cell int
	// ptrSlice: the value is a slice of pointers to nodes of marked types;
	// cells are the node of each element (-1 for nil).
	ptrSlice bool
	cells    []int
}

type gen struct {
	rng   *rand.Rand
	small bool // the function has a loop: keep values small
	tiny  bool // the function is recursive, and can take 2^n calls: up to 20
	edge  int  // the case number; the first cases use edge values

	// earlier gives the integer values of this call so far, by type. A new
	// value is sometimes an earlier one, because equal values are the
	// boundary of each comparison.
	earlier map[string][]value

	// anyCases are the dynamic types of an any input.
	anyCases []translate.AnyCase

	// scn is the initial heap of the call: the nodes that its pointer
	// arguments point to (issue #327).
	scn *heapScenario
}

func (g *gen) int(t *types.Basic) value {
	bits := map[types.BasicKind]uint{types.Int8: 8, types.Int16: 16, types.Int32: 32, types.Int64: 64, types.Int: 64,
		types.Uint8: 8, types.Uint16: 16, types.Uint32: 32, types.Uint64: 64, types.Uint: 64, types.Uintptr: 64}[t.Kind()]
	unsigned := t.Info()&types.IsUnsigned != 0
	var lo, hi int64
	var hiU uint64
	if unsigned {
		hiU = math.MaxUint64 >> (64 - bits)
	} else {
		lo = math.MinInt64 >> (64 - bits)
		hi = math.MaxInt64 >> (64 - bits)
	}
	var edges []string
	if g.small {
		edges = []string{"0", "1", "2", "3", "7", "10", "16"}
		if !g.tiny {
			edges = append(edges, "100")
		}
		if !unsigned {
			edges = append(edges, "-1", "-2", "-7")
		}
	} else if unsigned {
		edges = []string{"0", "1", "2", strconv.FormatUint(hiU, 10), strconv.FormatUint(hiU-1, 10), "7", "100"}
	} else {
		edges = []string{"0", "1", "-1", "2", "-2", strconv.FormatInt(lo, 10), strconv.FormatInt(lo+1, 10),
			strconv.FormatInt(hi, 10), strconv.FormatInt(hi-1, 10), "7", "-100"}
	}
	var s string
	switch {
	case g.rng.Intn(2) == 0:
		s = edges[g.rng.Intn(len(edges))]
	case g.tiny && unsigned:
		s = strconv.Itoa(g.rng.Intn(21))
	case g.tiny:
		s = strconv.Itoa(g.rng.Intn(41) - 20)
	case g.small && unsigned:
		s = strconv.FormatUint(min(uint64(g.rng.Intn(1001)), hiU), 10)
	case g.small:
		s = strconv.FormatInt(max(lo, min(hi, int64(g.rng.Intn(2001)-1000))), 10)
	case unsigned:
		s = strconv.FormatUint(g.rng.Uint64()&hiU, 10)
	default:
		v := int64(g.rng.Uint64())
		v = v << (64 - bits) >> (64 - bits)
		s = strconv.FormatInt(v, 10)
	}
	name := t.Name()
	if prev := g.earlier[name]; len(prev) > 0 && g.rng.Intn(4) == 0 {
		return prev[g.rng.Intn(len(prev))]
	}
	v := intValue(t, s)
	if g.earlier == nil {
		g.earlier = map[string][]value{}
	}
	g.earlier[name] = append(g.earlier[name], v)
	return v
}

// intValue is the integer s (in decimal) of the basic type t.
func intValue(t *types.Basic, s string) value {
	name := t.Name()
	lt := map[string]string{"int": "Int64", "int8": "Int8", "int16": "Int16", "int32": "Int32", "int64": "Int64",
		"uint": "UInt64", "uint8": "UInt8", "uint16": "UInt16", "uint32": "UInt32", "uint64": "UInt64",
		"byte": "UInt8", "rune": "Int32", "uintptr": "UInt64"}[name]
	leanLit := "(" + s + " : " + lt + ")"
	if strings.HasPrefix(s, "-") {
		// Lean elaborates a large negative literal by unification, which
		// can reach its recursion limit; ofInt has no such problem.
		leanLit = "(" + lt + ".ofInt (" + s + "))"
	}
	return value{goLit: name + "(" + s + ")", leanLit: leanLit, show: s}
}

// floatEdges are the float64 values that the first cases use: zeros,
// small and large values, the limits and the special values.
var floatEdges = []uint64{
	0x0000000000000000, 0x8000000000000000, // 0, -0
	0x3ff0000000000000, 0xbff0000000000000, // 1, -1
	0x3fe0000000000000, 0x3ff8000000000000, // 0.5, 1.5
	0x4004000000000000, 0xc004000000000000, // 2.5, -2.5
	0x4340000000000000, 0x43e0000000000000, // 2^53, 2^63
	0xc3e0000000000000, 0x7fefffffffffffff, // -2^63, MaxFloat64
	0x0000000000000001, 0x0010000000000000, // the smallest values
	0x7ff0000000000000, 0xfff0000000000000, // +Inf, -Inf
	0x7ff8000000000001, // NaN
	// The limits of the conversions to integer types (issue #145).
	0x405ff9999999999a, 0xc0601ccccccccccd, // the limits of int8
	0x4060000000000000, 0xc060200000000000, // just out of int8
	0x406ffccccccccccd, 0x4070000000000000, // the limit of uint8, and out of it
	0x40dffff99999999a, 0xc0e0001ccccccccd, // the limits of int16
	0x40e0000000000000, 0xc0e0002000000000, // just out of int16
	0x40effffccccccccd, 0x40f0000000000000, // the limit of uint16, and out of it
	0x41dffffffff9999a, 0xc1e00000001ccccd, // the limits of int32
	0x41e0000000000000, 0xc1e0000000200000, // just out of int32
	0x41effffffffccccd, 0x41f0000000000000, // the limit of uint32, and out of it
	0xbfeccccccccccccd, 0x41ead27480000000, // truncates to 0; int32 of the issue (#145)
	0x43efffffffffffff, 0x43f0000000000000, // the largest float64 below 2^64, and 2^64
}

// float makes a float input: a float64 from the edge values and from random
// bits, or a float32 from the float32 values of the same.
func (g *gen) float(t *types.Basic) value {
	var bits uint64
	switch {
	case g.edge < len(floatEdges) && g.rng.Intn(2) == 0:
		bits = floatEdges[g.edge]
	case g.rng.Intn(3) == 0:
		bits = floatEdges[g.rng.Intn(len(floatEdges))]
	case g.rng.Intn(2) == 0:
		// A value of moderate size, with some digits.
		bits = math.Float64bits(float64(g.rng.Intn(2001)-1000) / float64(1+g.rng.Intn(16)))
	default:
		bits = g.rng.Uint64()
	}
	if t.Kind() == types.Float32 {
		b32 := math.Float32bits(float32(math.Float64frombits(bits)))
		if g.rng.Intn(4) == 0 {
			b32 = g.rng.Uint32()
		}
		return float32Value(b32)
	}
	return float64Value(bits)
}

// float32Value is the float32 with the bits b32.
func float32Value(b32 uint32) value {
	show := "NaN"
	f32 := math.Float32frombits(b32)
	if f32 == f32 {
		show = strconv.FormatUint(uint64(b32), 10)
	}
	return value{goLit: fmt.Sprintf("math.Float32frombits(0x%08x)", b32), leanLit: fmt.Sprintf("(Float32.ofBits 0x%08x)", b32), show: show, plain: strconv.FormatFloat(float64(f32), 'g', -1, 32)}
}

// float64Value is the float64 with the bits.
func float64Value(bits uint64) value {
	show := "NaN"
	f64 := math.Float64frombits(bits)
	if f64 == f64 {
		show = strconv.FormatUint(bits, 10)
	}
	return value{goLit: fmt.Sprintf("math.Float64frombits(0x%016x)", bits), leanLit: fmt.Sprintf("(Float.ofBits 0x%016x)", bits), show: show, plain: strconv.FormatFloat(f64, 'g', -1, 64)}
}

func (g *gen) value(t types.Type) value {
	return named(t, g.value1(t))
}

// named gives v the type t, if t is a named basic type: Kind(uint8(3)).
func named(t types.Type, v value) value {
	if n, ok := types.Unalias(t).(*types.Named); ok {
		if _, isBasic := n.Underlying().(*types.Basic); isBasic {
			v.goLit = types.TypeString(t, qualifier) + "(" + v.goLit + ")"
		}
	}
	return v
}

// boolValue is the bool b.
func boolValue(b bool) value {
	s := strconv.FormatBool(b)
	return value{goLit: s, leanLit: s, show: s}
}

// nilError is the error nil.
var nilError = value{goLit: "error(nil)", leanLit: "(none : Option Go2Lean.Err)", show: "nil"}

// mapValue is the map of type t with the keys ks and the values vs.
func mapValue(t types.Type, ks, vs []value) value {
	var gs, ls, ss []string
	for i, k := range ks {
		gs = append(gs, k.goLit+": "+vs[i].goLit)
		ls = append(ls, "("+k.leanLit+", "+vs[i].leanLit+")")
		ss = append(ss, k.show+":"+vs[i].show)
	}
	return value{
		goLit:   types.TypeString(t, qualifier) + "{" + strings.Join(gs, ", ") + "}",
		leanLit: "(GoMap.ofList [" + strings.Join(ls, ", ") + "] : " + leanType(t) + ")",
		show:    "map[" + strings.Join(ss, " ") + "]",
	}
}

// sliceValue is the slice or array of type t with the elements es.
func sliceValue(t types.Type, es []value) value {
	var gs, ls, ss []string
	for _, v := range es {
		gs, ls, ss = append(gs, v.goLit), append(ls, v.leanLit), append(ss, v.show)
	}
	return value{
		goLit:   types.TypeString(t, qualifier) + "{" + strings.Join(gs, ", ") + "}",
		leanLit: "(Slice.ofList [" + strings.Join(ls, ", ") + "] : " + leanType(t) + ")",
		show:    "[" + strings.Join(ss, " ") + "]",
	}
}

// structValue is the struct of type t with the values fs of its fields.
func structValue(t types.Type, fs []value) value {
	st := t.Underlying().(*types.Struct)
	var gs, ls, ss []string
	for i, v := range fs {
		f := st.Field(i)
		gs = append(gs, f.Name()+": "+v.goLit)
		ls = append(ls, translate.LeanFieldName(f.Name())+" := "+v.leanLit)
		ss = append(ss, v.show)
	}
	name := types.TypeString(t, qualifier)
	if leanTypeName(t) == "Unit" {
		return value{goLit: name + "{}", leanLit: "()", show: "{}"}
	}
	return value{
		goLit:   name + "{" + strings.Join(gs, ", ") + "}",
		leanLit: "({ " + strings.Join(ls, ", ") + " } : " + leanTypeName(t) + ")",
		show:    "{" + strings.Join(ss, " ") + "}",
	}
}

func (g *gen) value1(t types.Type) value {
	if translate.HeapPtrElem(t) != nil {
		return g.heapPtr(t)
	}
	if k := stateKind(t); k != "" {
		return g.stateValue(k)
	}
	switch u := t.Underlying().(type) {
	case *types.Basic:
		if u.Info()&types.IsBoolean != 0 {
			return boolValue(g.rng.Intn(2) == 0)
		}
		if u.Info()&types.IsString != 0 {
			return g.str()
		}
		if u.Info()&types.IsFloat != 0 {
			return g.float(u)
		}
		return g.int(u)
	case *types.Interface:
		if isAny(t) {
			return g.anyValue()
		}
		// error
		if g.rng.Intn(2) == 0 {
			return nilError
		}
		m := g.str()
		return value{goLit: "fmt.Errorf(\"%s\", " + m.goLit + ")", leanLit: "(errorsNew " + m.leanLit + ")", show: "error(" + m.show + ")"}
	case *types.Map:
		n := g.rng.Intn(5)
		if g.edge == 0 {
			n = 0
		}
		seen := map[string]bool{}
		var ks, vs []value
		for i := 0; i < n; i++ {
			k := g.value(u.Key())
			if seen[k.show] {
				continue
			}
			seen[k.show] = true
			ks, vs = append(ks, k), append(vs, g.value(u.Elem()))
		}
		return mapValue(t, ks, vs)
	case *types.Slice, *types.Array:
		// A []byte is often the bytes of a string input, so that the
		// models of bytes get white space, separators and UTF-8.
		if sl, ok := u.(*types.Slice); ok && isByte(sl.Elem()) && g.rng.Intn(3) != 0 {
			return g.bytesOf(t, g.str())
		}
		var elem types.Type
		n := g.rng.Intn(7)
		if g.edge == 0 {
			n = 0
		}
		if a, ok := u.(*types.Array); ok {
			elem, n = a.Elem(), int(a.Len())
		} else {
			elem = u.(*types.Slice).Elem()
		}
		var es []value
		for i := 0; i < n; i++ {
			es = append(es, g.value(elem))
		}
		return sliceValue(t, es)
	case *types.Struct:
		var fs []value
		for i := 0; i < u.NumFields(); i++ {
			fs = append(fs, g.value(u.Field(i).Type()))
		}
		return structValue(t, fs)
	}
	panic("unsupported type " + t.String())
}

// anyValue makes an input of type any: nil, an error, or a value of one of
// the dynamic types that the model has (the cases of GoAny).
func (g *gen) anyValue() value {
	n := g.rng.Intn(len(g.anyCases) + 2)
	switch {
	case n == len(g.anyCases):
		return value{goLit: "interface{}(nil)", leanLit: "GoAny.nil", show: "nil"}
	case n > len(g.anyCases):
		v := g.value(types.Universe.Lookup("error").Type())
		return value{goLit: "interface{}(" + v.goLit + ")", leanLit: "(GoAny.ofError " + v.leanLit + ")", show: v.show}
	}
	c := g.anyCases[n]
	v := g.value(c.Type)
	return value{goLit: "interface{}(" + v.goLit + ")", leanLit: "(" + c.To() + " " + v.leanLit + ")", show: v.show}
}

// str makes a string input: often digits and letters, sometimes a rune of
// two bytes, a byte that is not valid UTF-8, a separator, a sign, white
// space (ASCII and Unicode), upper case letters, a number at the limit of a
// bit size, a base prefix of strconv, '_', a bool of strconv.ParseBool, "aa"
// (for matches that overlap), or a rune that case folding takes to an ASCII
// letter (U+212A, the Kelvin sign, and U+017F, the long s), U+FFFD (the
// replacement rune, which strings.ToValidUTF8 keeps as valid), the parts of
// a path ('/', ".", ".."), the parts of a URL ("http://", "%41", "[::1]"), and
// the parts of a regular expression ("[a-c]", "(b|c)", "a*"), and the parts
// of a time layout ("2006", "Jan", "15", "Z07:00", ".999").
func (g *gen) str() value {
	parts := []string{"0", "1", "7", "9", "a", "e", "o", "x", " ", "é", "\xff", ":", "-", "65535", "65536", "18446744073709551616",
		"+", "\t", "\n", " ", "\u0085", " ", "　", "\xe2\x80", "A", "Z", "HTTPS", "#", "127", "128", "9223372036854775808",
		"aa", "_", "0x", "0b", "0o", "0X", "true", "False", "k", "s", "K", "ſ", "\uFFFD"}
	n := g.rng.Intn(6)
	if g.edge == 0 {
		n = 0
	}
	var b strings.Builder
	for i := 0; i < n; i++ {
		b.WriteString(parts[g.rng.Intn(len(parts))])
	}
	return stringValue(b.String())
}

// stringValue is the string s.
func stringValue(s string) value {
	bs := make([]string, len(s))
	for i := 0; i < len(s); i++ {
		bs[i] = strconv.Itoa(int(s[i]))
	}
	return value{goLit: strconv.Quote(s), leanLit: "(GoString.ofList [" + strings.Join(bs, ", ") + "])", show: strconv.Quote(s)}
}

// isByte tells if t is byte (uint8).
func isByte(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Kind() == types.Uint8
}

// bytesOf makes a []byte input from the bytes of a string input.
func (g *gen) bytesOf(t types.Type, sv value) value {
	s, err := strconv.Unquote(sv.goLit)
	if err != nil {
		panic(err)
	}
	return bytesValue(t, s)
}

// bytesValue is the []byte of type t with the bytes of s.
func bytesValue(t types.Type, s string) value {
	var ls, ss []string
	for i := 0; i < len(s); i++ {
		ls = append(ls, strconv.Itoa(int(s[i])))
		ss = append(ss, strconv.Itoa(int(s[i])))
	}
	return value{
		goLit:   types.TypeString(t, qualifier) + "(" + strconv.Quote(s) + ")",
		leanLit: "(Slice.ofList [" + strings.Join(ls, ", ") + "] : " + leanType(t) + ")",
		show:    "[" + strings.Join(ss, " ") + "]",
	}
}

func isAny(t types.Type) bool {
	// A type parameter constrained by any also has an empty underlying
	// interface. It still needs instantiation before run-diff can call it.
	switch t := types.Unalias(t).(type) {
	case *types.Interface:
		return t.Empty()
	case *types.Named:
		obj := t.Obj()
		return obj.Pkg() != nil && obj.Pkg().Path() == "database/sql/driver" && obj.Name() == "Value"
	}
	return false
}

func isError(t types.Type) bool {
	return types.Identical(t, types.Universe.Lookup("error").Type())
}

// testPkg is the package under test: its names are not qualified, and those
// of other packages are (time.Duration). Hold testPkgMu while you set it and
// make text with it, so that the tests can run in parallel.
var (
	testPkgMu sync.Mutex
	testPkg   *types.Package
)

// qualifier qualifies a type in the Go test.
func qualifier(p *types.Package) string {
	if p == testPkg {
		return ""
	}
	if goTestImports[p.Path()] {
		return p.Name()
	}
	return goDepAlias(p.Path())
}

// messageQualifier qualifies a type in a message, as Go does.
func messageQualifier(p *types.Package) string {
	if p == testPkg {
		return ""
	}
	return p.Name()
}

func leanType(t types.Type) string {
	if k := stateKind(t); k != "" {
		return leanStateType(k)
	}
	if n := translate.HeapPtrElem(t); n != nil {
		return "(Option (Ref " + typeName(n) + translate.HeapTag(n.Obj()) + "))" // the element of a slice of pointers (heapinputs.go)
	}
	switch u := t.Underlying().(type) {
	case *types.Basic:
		if u.Info()&types.IsBoolean != 0 {
			return "Bool"
		}
		if u.Info()&types.IsString != 0 {
			return "GoString"
		}
		if u.Info()&types.IsFloat != 0 {
			if u.Kind() == types.Float32 {
				return "Float32"
			}
			return "Float"
		}
		return map[types.BasicKind]string{types.Int: "Int64", types.Int8: "Int8", types.Int16: "Int16", types.Int32: "Int32",
			types.Int64: "Int64", types.Uint: "UInt64", types.Uint8: "UInt8", types.Uint16: "UInt16",
			types.Uint32: "UInt32", types.Uint64: "UInt64", types.Uintptr: "UInt64"}[u.Kind()]
	case *types.Slice:
		return "(Slice " + leanType(u.Elem()) + ")"
	case *types.Array:
		return "(Slice " + leanType(u.Elem()) + ")"
	case *types.Map:
		return "(GoMap " + leanType(u.Key()) + " " + leanType(u.Elem()) + ")"
	}
	if isError(t) {
		return "(Option Go2Lean.Err)"
	}
	if isAny(t) {
		return "GoAny"
	}
	return leanTypeName(t)
}

// leanTypeName is the Lean name of a named type of the package under test,
// which is in «» if it is a token of Lean (issue #364): the name of a type of
// another package is qualified, as Go qualifies it.
func leanTypeName(t types.Type) string {
	if st, ok := types.Unalias(t).(*types.Struct); ok && st.NumFields() == 0 {
		return "Unit" // struct{}
	}
	if n, ok := types.Unalias(t).(*types.Named); ok && n.Obj().Pkg() == testPkg {
		return instanceOf(n, translate.LeanName(n.Obj().Name()))
	}
	if n, ok := types.Unalias(t).(*types.Named); ok {
		if name := depNamed(n); name != "" {
			return instanceOf(n, name)
		}
	}
	return types.TypeString(t, messageQualifier)
}

// The Go side prints each result with fmt.Sprint. A tuple is (a, b). The
// final values of the slice arguments that the function writes come after
// the results, as in the Lean model.
const goHelpers = `// go2leanFailed are the //diff:holds properties of the call that are false.
var go2leanFailed []string

func go2leanRun(i int, f func() string) (panicked bool) {
	s := func() (s string) {
		defer func() {
			if recover() != nil {
				s = "panic"
				panicked = true
			}
		}()
		return f()
	}()
	fmt.Printf("RESULT %d %s\n", i, go2leanEsc(s))
	for _, f := range go2leanFailed {
		fmt.Printf("FAIL %d %s\n", i, go2leanEsc(f))
	}
	go2leanFailed = nil
	return panicked
}

// go2leanEsc writes each byte that is not printable ASCII as \xHH, as the
// Lean side does: Lean strings cannot hold bytes that are not UTF-8.
var _ = time.Second

func go2leanF64(x float64) string {
	if x != x {
		return "NaN"
	}
	return fmt.Sprint(math.Float64bits(x))
}

func go2leanF32(x float32) string {
	if x != x {
		return "NaN"
	}
	return fmt.Sprint(math.Float32bits(x))
}

func go2leanEsc(s string) string {
	var b []byte
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c >= 0x20 && c < 0x7f && c != '\\' {
			b = append(b, c)
		} else {
			b = append(b, fmt.Sprintf("\\x%02x", c)...)
		}
	}
	return string(b)
}

`

// goChildHelpers runs the calls in a child process, the test binary again,
// so that a call that ends the process (os.Exit, log.Fatal, a fatal error of
// the run time such as "sync: unlock of unlocked mutex") or that never
// returns (a deadlock) has a result too: the parent prints "exit N" (the
// status of the process), "fatal" or "hang" for that call, and starts a new
// child at the next call. The Lean side prints "exit N" for GoError.exit,
// and never "fatal" or "hang".
//
// A call in go2leanSkip does not run: the model stopped it at the bound of a
// loop (//lean:may_block), and Go can loop there without end. go2leanName has
// the function of each call that can block: after go2leanHangs calls of one
// that hang, the others do not run either.
const goChildHelpers = `var go2leanHang, go2leanHangs = 20 * time.Second, 2

var go2leanSkip = map[int]bool{}
var go2leanName = map[int]string{}

// The next call runs in a new process (issue #866).
var go2leanRestart = map[int]bool{}

func go2leanMain(t *testing.T, calls []func() string) {
	if s := os.Getenv("GO2LEAN_DIFF_FROM"); s != "" {
		from, _ := strconv.Atoi(s)
		for i := from; i < len(calls); i++ {
			fmt.Printf("CALL %d\n", i)
			if go2leanSkip[i] {
				fmt.Printf("RESULT %d not run\n", i)
				if go2leanReset {
					fmt.Println("RESTART")
					return
				}
				continue
			}
			if go2leanRun(i, calls[i]) && go2leanReset || go2leanRestart[i] {
				// A panic ends the program in the model: the next call
				// runs in a new process (issue #134).
				fmt.Println("RESTART")
				return
			}
		}
		fmt.Println("DONE")
		return
	}
	hangs := map[string]int{}
	for from := 0; from < len(calls); {
		if hangs[go2leanName[from]] >= go2leanHangs {
			fmt.Printf("RESULT %d not run\n", from)
			from++
			continue
		}
		next, hung, err := go2leanChild(from)
		if err != nil {
			t.Fatal(err)
		}
		if hung && go2leanName[next-1] != "" {
			hangs[go2leanName[next-1]]++
		}
		from = next
	}
}

// go2leanChild runs the calls from the index from in a child process, and
// gives the index of the next call to run, and if the last call hung.
func go2leanChild(from int) (int, bool, error) {
	cmd := exec.Command(os.Args[0], "-test.run=^TestGo2LeanDiff$")
	cmd.Env = append(os.Environ(), "GO2LEAN_DIFF_FROM="+strconv.Itoa(from))
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.StdoutPipe()
	if err != nil {
		return 0, false, err
	}
	if err := cmd.Start(); err != nil {
		return 0, false, err
	}
	lines := make(chan string)
	go func() {
		sc := bufio.NewScanner(out)
		sc.Buffer(nil, 1<<24)
		for sc.Scan() {
			lines <- sc.Text()
		}
		close(lines)
	}()
	cur := -1
	timer := time.NewTimer(go2leanHang)
	defer timer.Stop()
	for {
		select {
		case line, ok := <-lines:
			if !ok {
				werr := cmd.Wait()
				if cur < 0 {
					return 0, false, fmt.Errorf("the child process ended before a call: %v\n%s", werr, stderr.String())
				}
				var ee *exec.ExitError
				switch {
				case strings.Contains(stderr.String(), "fatal error:"):
					fmt.Printf("RESULT %d fatal\n", cur)
				case werr == nil:
					fmt.Printf("RESULT %d exit 0\n", cur)
				case errors.As(werr, &ee) && ee.ExitCode() >= 0:
					fmt.Printf("RESULT %d exit %d\n", cur, ee.ExitCode())
				default:
					return 0, false, fmt.Errorf("call %d: %v\n%s", cur, werr, stderr.String())
				}
				return cur + 1, false, nil
			}
			if line == "RESTART" {
				for range lines {
				}
				_ = cmd.Wait()
				return cur + 1, false, nil
			}
			if line == "DONE" {
				for range lines {
				}
				return 1 << 62, false, cmd.Wait()
			}
			if rest, ok := strings.CutPrefix(line, "CALL "); ok {
				cur, _ = strconv.Atoi(rest)
				timer.Reset(go2leanHang)
				continue
			}
			fmt.Println(line)
		case <-timer.C:
			_ = cmd.Process.Kill()
			for range lines {
			}
			_ = cmd.Wait()
			if cur < 0 {
				return 0, false, fmt.Errorf("the child process did not start a call")
			}
			fmt.Printf("RESULT %d hang\n", cur)
			return cur + 1, true, nil
		}
	}
}

`

func goCall(fn translate.Func, args []value, holds []string, scn *heapScenario) string {
	var b strings.Builder
	sig := fn.Obj.Type().(*types.Signature)
	if scn != nil {
		// The nodes that the pointer arguments reach (issue #327).
		b.WriteString(scn.goSetup())
	}
	for i, a := range args {
		fmt.Fprintf(&b, "\t\ta%d := %s\n", i, a.goLit)
	}
	var argNames []string
	for i := range args {
		argNames = append(argNames, fmt.Sprintf("a%d", i))
	}
	if sig.Variadic() && len(argNames) > 0 {
		// The ... parameter is a slice in the model: f(xs...) (issue #94).
		argNames[len(argNames)-1] += "..."
	}
	callee := fn.Obj.Name() + "(" + strings.Join(argNames, ", ") + ")"
	if sig.Recv() != nil {
		callee = "a0." + fn.Obj.Name() + "(" + strings.Join(argNames[1:], ", ") + ")"
	}
	var results []string
	for i := 0; i < sig.Results().Len(); i++ {
		results = append(results, fmt.Sprintf("r%d", i))
	}
	if len(results) > 0 {
		fmt.Fprintf(&b, "\t\t%s := %s\n", strings.Join(results, ", "), callee)
	} else {
		fmt.Fprintf(&b, "\t\t%s\n", callee)
	}
	b.WriteString(goHolds(sig, holds))
	shown := append([]string{}, results...)
	shownTypes := make([]types.Type, len(shown))
	for i := range shown {
		shownTypes[i] = sig.Results().At(i).Type()
	}
	params := allParams(sig)
	for _, i := range fn.InOut {
		shown = append(shown, fmt.Sprintf("a%d", i))
		shownTypes = append(shownTypes, params[i].Type())
	}
	for i, s := range shown {
		shown[i] = "fmt.Sprint(" + s + ")"
		if showsState(shownTypes[i]) {
			shown[i] = "go2leanShow(" + s + ")"
			continue
		}
		if showsPlain(shownTypes[i], fn.Obj.Pkg()) {
			// Through the address: reflect.ValueOf of an any gives the value in it.
			shown[i] = "go2leanPlain(reflect.ValueOf(&" + s + ").Elem())"
			continue
		}
		if i < sig.Results().Len() {
			// A float result is its bits: the Lean side prints the same.
			if b, ok := sig.Results().At(i).Type().Underlying().(*types.Basic); ok && b.Info()&types.IsFloat != 0 {
				if b.Kind() == types.Float32 {
					shown[i] = "go2leanF32(float32(" + s + "))"
				} else {
					shown[i] = "go2leanF64(float64(" + s + "))"
				}
			} else if _, named := types.Unalias(sig.Results().At(i).Type()).(*types.Named); named && ok {
				// A named type such as time.Duration has a String method that the
				// model does not run: show the value of its underlying type.
				shown[i] = "fmt.Sprint(" + b.Name() + "(" + s + "))"
			} else if u := plainStruct(sig.Results().At(i).Type()); u != "" {
				// A struct with a String or Error method: the model prints the
				// fields, as fmt does without the method (issue #146).
				shown[i] = "fmt.Sprint((" + u + ")(" + s + "))"
			} else if u := basicContainer(sig.Results().At(i).Type()); u != "" {
				// So is a named array or slice of a basic type, such as
				// uuid.UUID ([16]byte), whose String method the model does not run.
				shown[i] = "fmt.Sprint((" + u + ")(" + s + "))"
			}
		}
	}
	suffix := ""
	if scn != nil {
		// The nodes that the pointer arguments and results reach, numbered
		// in one walk, are printed after the results (as the model does).
		var lines string
		lines, suffix = goHeapShown(fn, shown, results)
		b.WriteString(lines)
	}
	switch len(shown) {
	case 0:
		fmt.Fprintf(&b, "\t\treturn \"()\"%s\n", suffix)
	case 1:
		fmt.Fprintf(&b, "\t\treturn %s%s\n", shown[0], suffix)
	default:
		fmt.Fprintf(&b, "\t\treturn \"(\" + %s + \")\"%s\n", strings.Join(shown, " + \", \" + "), suffix)
	}
	b.WriteString("\t\t_ = 0\n")
	return strings.Replace(b.String(), "\t\t_ = 0\n", "", 1)
}

// showsPlain tells if goCall prints a value of type t, in a call of a function of pkg, with
// go2leanPlain.
func showsPlain(t types.Type, pkg *types.Package) bool {
	return hidesString(t, pkg) || showsAny(t, map[types.Type]bool{})
}

// convertsStruct tells if goCall prints a result of type t with a conversion to the struct
// type of t, which the Go test then has to write.
func convertsStruct(t types.Type, pkg *types.Package) bool {
	return !showsState(t) && !showsPlain(t, pkg) && plainStruct(t) != ""
}

// leanResult is showResult, which also gives the name of a recursive call
// whose measure does not get smaller, and tells a slice expression past the
// length of the slice from a panic (see cutStop). The name of a definition
// of the harness ends with ', which no Go name has, so that a function of the
// package cannot have the same name.
var leanResult = `
def diffResult' {α : Type} (fmt : α → _root_.String) (x : GoM α) : _root_.String :=
  match x with
  | .error (.panic m) => if m.startsWith ` + strconv.Quote(translate.StopPrefix) + ` then "panic " ++ m else "panic"
  | .error .pastLen => "panic " ++ ` + strconv.Quote(translate.StopPrefix+sliceCapacity) + `
  | .error .otherKey => "panic " ++ ` + strconv.Quote(translate.StopPrefix+otherKey) + `
  | x => showResult fmt x
`

// leanLits has the literals that runLit writes. Slice.ofList and
// GoString.ofList prove the length of each literal when Lean elaborates it;
// these check it when they run. The names of Lean have _root_, here and in
// writeLeanCalls: a Go package can have its own List, Array or Nat.
const leanLits = `
@[noinline] def diffSlice' {α : Type} (l : _root_.List α) : Slice α :=
  if h : l.length < 2 ^ 63 then Slice.ofList l h else panic! "a literal is too long"

@[noinline] def diffString' (l : _root_.List _root_.Nat) : GoString :=
  if h : (l.map UInt8.ofNat).length < 2 ^ 63 then GoString.ofList (l.map UInt8.ofNat) h else panic! "a literal is too long"
`

var (
	natLit = regexp.MustCompile(`\((\d+) : (U?Int(?:8|16|32|64))\)`)
	negLit = regexp.MustCompile(`\((U?Int(?:8|16|32|64))\.ofInt \(-(\d+)\)\)`)
	strLit = regexp.MustCompile(`GoString\.ofList (\[[\d, ]*\])`)
)

// runLit writes the literals of a Lean term that the harness only runs in a
// form with the same value that Lean elaborates in much less time: no search
// for the instance of each number, and no proof of the length of each slice
// and string. It is for the inputs of the calls, which value.leanLit writes: a
// literal in another form stays as it is.
func runLit(lit string) string {
	lit = natLit.ReplaceAllString(lit, "($2.ofNat $1)")
	lit = negLit.ReplaceAllStringFunc(lit, func(s string) string {
		m := negLit.FindStringSubmatch(s)
		n, err := strconv.ParseUint(m[2], 10, 64)
		if err != nil || n == 0 {
			return s
		}
		return fmt.Sprintf("(%s.ofInt (.negSucc %d))", m[1], n-1)
	})
	lit = strLit.ReplaceAllString(lit, "diffString' $1")
	return strings.ReplaceAll(lit, "(Slice.ofList [", "(diffSlice' [")
}

// writeLeanCalls writes the part of the Lean file that runs the calls and
// prints their results: main, in the namespace of the model.
//
// Lean takes much longer to elaborate and compile a call than to run it, and
// most of that is the text of the result (the instances of GoShow). So each
// function has one definition that calls it and prints its results
// (diffFn0'), and a call is only a closure that gives it the arguments. The
// types of the parameters are those that the function gives them.
//
// A call is a closure, and the definition is not inlined, so that each call
// is computed when the loop comes to it, after its marker: in one body the
// compiler would compute two equal calls once, and the placeholders of the
// second would be lost (issue #797).
func writeLeanCalls(lean *strings.Builder, res *translate.Result, calls []call) {
	// The type of a call, and its parameter.
	typ, param := "Unit → _root_.String", "_"
	if res.State {
		// The calls run one after the other from one state (issue #134),
		// as in the Go process; an error starts again from {}.
		lean.WriteString(strings.ReplaceAll(leanStateRun, "Mem", res.MemName))
		typ, param = res.MemName+" → _root_.String × "+res.MemName, "mem"
	}
	shows := map[string]string{} // the definition of each function
	terms := make([]string, len(calls))
	for i, c := range calls {
		switch {
		case c.scn != nil && res.State:
			terms[i] = fmt.Sprintf("diffRunState' (fun (s : _root_.String) => s) diffAct%d' mem", i)
			continue
		case c.scn != nil:
			terms[i] = fmt.Sprintf("diffResult' (fun (s : _root_.String) => s) ((diffAct%d').run' {})", i)
			continue
		}
		show, ok := shows[c.fn.Name]
		if !ok {
			show = fmt.Sprintf("diffFn%d'", len(shows))
			shows[c.fn.Name] = show
			var names string
			var params []value
			for j := range c.args {
				a := fmt.Sprintf("a%d'", j)
				names += a + " "
				params = append(params, value{leanLit: a})
			}
			if res.State {
				fmt.Fprintf(lean, "\n@[noinline] def %s := fun %s(mem : %s) => %s\n", show, names, res.MemName, leanStateCall(c.fn, params))
			} else {
				fmt.Fprintf(lean, "\n@[noinline] def %s := fun %s(_ : Unit) => %s\n", show, names, leanCall(c.fn, params))
			}
		}
		terms[i] = show
		for _, a := range c.args {
			terms[i] += " " + runLit(a.leanLit)
		}
		if res.State {
			terms[i] += " mem"
		} else {
			terms[i] += " ()"
		}
	}
	// A term with thousands of calls is slow to elaborate, so main runs
	// parts of 50 calls.
	const partSize = 50
	var main strings.Builder
	for i := 0; i < len(calls); i += partSize {
		part := fmt.Sprintf("diffPart%d'", i/partSize)
		fmt.Fprintf(lean, "\ndef %s : _root_.Array (%s) := #[\n", part, typ)
		for j, t := range terms[i:min(i+partSize, len(terms))] {
			if j > 0 {
				lean.WriteString(",\n")
			}
			fmt.Fprintf(lean, "  fun %s => %s", param, t)
		}
		lean.WriteString("]\n")
		if res.State {
			fmt.Fprintf(&main, "  let mem ← diffRunPart' %d %s mem\n", i, part)
		} else {
			fmt.Fprintf(&main, "  diffRunPart' %d %s\n", i, part)
		}
	}
	if res.State {
		fmt.Fprintf(lean, "\n"+noRestart+`
def diffRunPart' (first : _root_.Nat) (part : _root_.Array (%[1]s)) (mem0 : %[2]s) : IO %[2]s := do
  let mut mem := mem0
  let mut i := first
  for c in part do
    IO.eprintln s!"%[3]s{i}"
    let (out, mem') := c mem
    mem := if diffRestart'.contains i then {} else mem'
    IO.println s!"RESULT {i} {out}"
    i := i + 1
  return mem

def diffMain' : IO Unit := do
  let mem : %[2]s := {}
%[4]s  let _ := mem
`, typ, res.MemName, callMarker, main.String())
		return
	}
	fmt.Fprintf(lean, `
def diffRunPart' (first : _root_.Nat) (part : _root_.Array (%s)) : IO Unit := do
  let mut i := first
  for c in part do
    IO.eprintln s!"%s{i}"
    IO.println s!"RESULT {i} {c ()}"
    i := i + 1

def diffMain' : IO Unit := do
%s`, typ, callMarker, main.String())
}

func leanCall(fn translate.Func, args []value) string {
	call := fn.PlainCall()
	for _, a := range args {
		call += " " + a.leanLit
	}
	call = runIO(fn, call)
	return "diffResult' (" + leanShow(fn) + ") (" + call + ")"
}

// leanShow gives the Lean function that prints the results of fn.
func leanShow(fn translate.Func) string {
	sig := fn.Obj.Type().(*types.Signature)
	n := sig.Results().Len() + len(fn.InOut)
	var show string
	switch n {
	case 0:
		show = "fun _ => \"()\""
	case 1:
		show = "goShow"
	default:
		var parts []string
		for i := 0; i < n; i++ {
			parts = append(parts, "goShow r"+proj(i, n))
		}
		show = "fun r => \"(\" ++ " + strings.Join(parts, " ++ \", \" ++ ") + " ++ \")\""
	}
	return show
}

// leanStateRun runs a call from a state of the package (issue #134), and
// gives the text of the result and the next state: {} after an error, as
// Go starts a new process after a panic (go2leanReset) or an exit.
const leanStateRun = `
def diffRunState' {α : Type} (fmt : α → _root_.String) (x : HeapM Mem α) (m : Mem) : _root_.String × Mem :=
  match x.run m with
  | .ok (v, m') => (fmt v, m')
  | .error e => (diffResult' fmt (.error e), {})

def diffRunPlain' {α : Type} (fmt : α → _root_.String) (x : GoM α) (m : Mem) : _root_.String × Mem :=
  match x with
  | .ok v => (fmt v, m)
  | .error e => (diffResult' fmt (.error e), {})
`

// leanStateCall is leanCall in a package with a state: a function that
// uses it runs from the state mem, the others as leanCall runs them.
func leanStateCall(fn translate.Func, args []value) string {
	call := fn.PlainCall()
	for _, a := range args {
		call += " " + a.leanLit
	}
	if !fn.Heap {
		call = runIO(fn, call)
	}
	show := leanShow(fn)
	if fn.Heap {
		return "diffRunState' (" + show + ") (" + call + ") mem"
	}
	return "diffRunPlain' (" + show + ") (" + call + ") mem"
}

// runIO gives the GoM term of a call: a function that reads an input runs
// in GoIO, from the world at the start (issue #138). The compiled model gives
// the same value at each tick, so the world does not change what it prints.
// A function that uses the heap runs in HeapM, from the empty heap (issue
// #90).
func runIO(fn translate.Func, call string) string {
	if fn.Input || fn.Heap {
		return "((" + call + ").run' {})"
	}
	return call
}

func proj(i, n int) string {
	s := ""
	for j := 0; j < i; j++ {
		s += ".2"
	}
	if i < n-1 {
		s += ".1"
	}
	return s
}

func callString(fn translate.Func, args []value) string {
	return callStringAs(fn, args, false)
}

// callStringAs writes the call; with plain, a float is written as a person
// does (-1.5), not as its bits.
func callStringAs(fn translate.Func, args []value, plain bool) string {
	var ss []string
	for _, a := range args {
		if plain && a.plain != "" {
			ss = append(ss, a.plain)
			continue
		}
		ss = append(ss, a.show)
	}
	return fn.Name + "(" + strings.Join(ss, ", ") + ")"
}

// leanShowAny prints an any: its dynamic type, and the value. go2leanAny does it
// in Go. The text of fmt would hide the type (an int and an int64 have the same
// one), and it has the result of a String method, which the model does not run.
const leanShowAny = `
partial def go2leanShowAny : GoAny → _root_.String
  | .nil => "<nil>"
  | .err e => goShow (some e)
  | .bool v => "bool(" ++ goShow v ++ ")"
  | .int v => "int(" ++ goShow v ++ ")"
  | .int8 v => "int8(" ++ goShow v ++ ")"
  | .int16 v => "int16(" ++ goShow v ++ ")"
  | .int32 v => "int32(" ++ goShow v ++ ")"
  | .int64 v => "int64(" ++ goShow v ++ ")"
  | .uint v => "uint(" ++ goShow v ++ ")"
  | .uint8 v => "uint8(" ++ goShow v ++ ")"
  | .uint16 v => "uint16(" ++ goShow v ++ ")"
  | .uint32 v => "uint32(" ++ goShow v ++ ")"
  | .uint64 v => "uint64(" ++ goShow v ++ ")"
  | .uintptr v => "uintptr(" ++ goShow v ++ ")"
  | .string v => "string(" ++ goShow v ++ ")"
  | .float64 v => "float64(" ++ goShow v ++ ")"
  | .float32 v => "float32(" ++ goShow v ++ ")"
  | .named n [.list vs] => (if n.startsWith "[]" then "" else n ++ "{") ++
      "[" ++ " ".intercalate (vs.map go2leanShowAny) ++ "]" ++ (if n.startsWith "[]" then "" else "}")
  | .named n fs => n ++ "{" ++ " ".intercalate (fs.map go2leanShowAny) ++ "}"
  | .list vs => "[" ++ " ".intercalate (vs.map go2leanShowAny) ++ "]"
  | .ptr v => "&" ++ go2leanShowAny v

instance : GoShow GoAny := ⟨go2leanShowAny⟩
`

// ownAnyPath gives the text of the package under test in the name of a type in an
// any. It is empty if the package has no type that can be in one.
func ownAnyPath(cases []translate.AnyCase) string {
	for _, c := range cases {
		if n, ok := c.Type.(*types.Named); ok {
			return strings.TrimSuffix(c.ID, "."+n.Obj().Name())
		}
	}
	return ""
}

// printsError tells if fmt prints a value of type t with its Error method.
func printsError(t types.Type) bool {
	return types.Implements(t, types.Universe.Lookup("error").Type().Underlying().(*types.Interface))
}

// leanShowInstanceAs gives the instance that prints the struct ty, whose Lean name is name, as
// fmt does: {v1 v2}.
func leanShowInstanceAs(ty types.Type, name string) string {
	st := ty.Underlying().(*types.Struct)
	var parts []string
	for i := 0; i < st.NumFields(); i++ {
		parts = append(parts, "goShow x."+translate.LeanFieldName(st.Field(i).Name()))
	}
	body := `"{}"`
	if len(parts) > 0 {
		body = `"{" ++ " ".intercalate [` + strings.Join(parts, ", ") + `] ++ "}"`
	}
	if printsError(ty) {
		// fmt prints a value of an error type with its Error method.
		body = "goShow (Err.textOf (toErr x))"
	}
	return fmt.Sprintf("\ninstance : GoShow %s := ⟨fun x => %s⟩\n", name, body)
}

// noClosedTerms puts set_option compiler.extract_closed false before the
// namespace of the model, after its imports (an option cannot come before an
// import). A model with no namespace is an error, not a harness that does not
// compile or that computes the stand-ins once.
func noClosedTerms(model string) (string, error) {
	i := strings.Index(model, "\nnamespace ")
	if i < 0 {
		return "", fmt.Errorf("run-diff: the model has no namespace, so the harness cannot turn off closed terms before it")
	}
	return model[:i] + "\nset_option compiler.extract_closed false\n" + model[i:], nil
}

// runGo adds the test file to the package with -overlay and runs it. The
// files of replace (by path) take the place of files of the package.
func runGo(dir, src string, replace map[string][]byte) (map[int]string, error) {
	m, _, err := runGoFails(dir, src, replace)
	return m, err
}

// runGoFails is runGo, and gives the properties (//diff:holds) that failed
// for each call too.
func runGoFails(dir, src string, replace map[string][]byte) (map[int]string, map[int][]string, error) {
	tmp, err := os.MkdirTemp("", "go2lean-diff")
	if err != nil {
		return nil, nil, err
	}
	defer os.RemoveAll(tmp)
	abs, err := filepath.Abs(filepath.Join(dir, "zz_go2lean_diff_test.go"))
	if err != nil {
		return nil, nil, err
	}
	file := filepath.Join(tmp, "diff_test.go")
	if err := os.WriteFile(file, []byte(src), 0o644); err != nil {
		return nil, nil, err
	}
	files := map[string]string{abs: file}
	n := 0
	for path, content := range replace {
		p, err := filepath.Abs(path)
		if err != nil {
			return nil, nil, err
		}
		n++
		f := filepath.Join(tmp, fmt.Sprintf("replace%d.go", n))
		if err := os.WriteFile(f, content, 0o644); err != nil {
			return nil, nil, err
		}
		files[p] = f
	}
	overlay, _ := json.Marshal(map[string]any{"Replace": files})
	ov := filepath.Join(tmp, "overlay.json")
	if err := os.WriteFile(ov, overlay, 0o644); err != nil {
		return nil, nil, err
	}
	cmd := exec.Command("go", "test", "-vet=off", "-overlay", ov, "-run", "^TestGo2LeanDiff$", "-count=1", "-v", ".")
	cmd.Dir = dir
	out, err := cmd.CombinedOutput()
	if err != nil {
		return nil, nil, fmt.Errorf("go test: %v\n%s", err, out)
	}
	return results(out), failures(out), nil
}

// runLean runs the Lean file in the Lean project.
func runLean(leanDir, src string) (map[int]string, string, error) {
	tmp, err := os.MkdirTemp("", "go2lean-diff")
	if err != nil {
		return nil, "", err
	}
	defer os.RemoveAll(tmp)
	file := filepath.Join(tmp, "Diff.lean")
	if err := os.WriteFile(file, []byte(src), 0o644); err != nil {
		return nil, "", err
	}
	cmd := exec.Command("lake", "env", "lean", "--run", file)
	cmd.Dir = leanDir
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if err != nil {
		return nil, "", fmt.Errorf("lean: %v\n%s%s", err, out, stderr.String())
	}
	return results(out), stderr.String(), nil
}

func results(out []byte) map[int]string {
	m := map[int]string{}
	for _, line := range strings.Split(string(out), "\n") {
		rest, ok := strings.CutPrefix(strings.TrimSpace(line), "RESULT ")
		if !ok {
			continue
		}
		num, val, _ := strings.Cut(rest, " ")
		if i, err := strconv.Atoi(num); err == nil {
			m[i] = val
		}
	}
	return m
}

// Print writes a report.
func (r *Report) Print(w io.Writer, dir string) {
	fmt.Fprintf(w, "%s: %d calls, %d with different results", dir, r.Calls, len(r.Mismatches)+len(r.Failed))
	if len(r.Unknown) > 0 {
		fmt.Fprintf(w, ", %d with a result that the model does not know", len(r.Unknown))
	}
	fmt.Fprintln(w)
	r.printToolchain(w)
	sort.Strings(r.Skipped)
	for _, s := range r.Skipped {
		if why := r.SkipReasons[s]; why != "" {
			fmt.Fprintf(w, "  skipped %s: %s\n", s, why)
			continue
		}
		fmt.Fprintf(w, "  skipped %s: the test cannot make inputs of its types or print its results\n", s)
	}
	for _, m := range r.Mismatches {
		fmt.Fprintf(w, "  %s\n    Go:   %s\n    Lean: %s\n", m.Call, m.Go, m.Lean)
	}
	for _, m := range r.Failed {
		fmt.Fprintf(w, "  %s\n    Go:   %s\n    false in Go: %s\n", m.Call, m.Go, strings.TrimPrefix(m.Lean, "//diff:holds "))
	}
	r.printUnknown(w)
	for _, sr := range r.Systems {
		sr.print(w, dir)
	}
}

// basicContainer gives the Go text of the underlying type of a named array or
// slice type whose elements are of a basic type that is not named, such as
// [16]uint8 for uuid.UUID, and "" for any other type. fmt.Sprint of the
// underlying type prints the elements, as the Lean side does, and not the
// text of a String method of the named type.
func plainStruct(t types.Type) string {
	if _, named := types.Unalias(t).(*types.Named); !named {
		return ""
	}
	st, ok := t.Underlying().(*types.Struct)
	if !ok {
		return ""
	}
	has := false
	for _, ty := range []types.Type{t, types.NewPointer(t)} {
		ms := types.NewMethodSet(ty)
		for i := 0; i < ms.Len(); i++ {
			switch ms.At(i).Obj().Name() {
			case "String":
				has = true
			case "Error":
				// The model runs Error (fmt prints an error with it), so
				// Go and the model print the same: leave it to fmt.
				return ""
			}
		}
	}
	if !has {
		return ""
	}
	return types.TypeString(st, qualifier)
}

func basicContainer(t types.Type) string {
	if _, named := types.Unalias(t).(*types.Named); !named {
		return ""
	}
	var elem types.Type
	switch u := t.Underlying().(type) {
	case *types.Array:
		elem = u.Elem()
	case *types.Slice:
		elem = u.Elem()
	default:
		return ""
	}
	if b, ok := types.Unalias(elem).(*types.Basic); !ok || b.Info()&types.IsFloat != 0 {
		return ""
	}
	return types.TypeString(t.Underlying(), nil)
}

// UnicodeMismatch says whether the models of the package depend on the
// Unicode tables and the Go that ran the real code has other tables: then a
// "differ" may be a difference of versions, and an "agree" says the model
// agrees with this Go, which is not the target.
func (r *Report) UnicodeMismatch() bool {
	return len(r.Unicode) > 0 && !r.Toolchain.Matches()
}

// printToolchain says loudly that the comparison is with another Unicode.
func (r *Report) printToolchain(w io.Writer) {
	if !r.UnicodeMismatch() {
		return
	}
	fmt.Fprintf(w, "  WARNING: the models %s depend on the Unicode tables: they are Unicode %s (Go %s), and the real code ran with %s.\n",
		strings.Join(r.Unicode, ", "), translate.TargetUnicode, translate.TargetGo, r.Toolchain.Describe())
	if len(r.Mismatches)+len(r.Failed) > 0 {
		fmt.Fprintln(w, "  A difference below can come from the Unicode versions, not from the model: run it again with Go "+translate.TargetGo+" (go2lean run-diff -require-target-go refuses to run with another Unicode).")
	} else {
		fmt.Fprintln(w, "  No difference: the model agrees with this Go on these inputs, not with Go "+translate.TargetGo+".")
	}
}
