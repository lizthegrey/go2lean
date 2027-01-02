// Package translate translates a Go package into a Lean 4 model.
//
// Each Go function becomes a Lean function in the GoM monad (in GoIO if it
// reads an input: see inputs.go), and each function's contract (its //lean:requires and //lean:ensures comments)
// becomes a Lean definition F.spec. The proofs are in a separate file that
// the translator makes one time; see ProofStub.
//
// The translator never drops Go code that a proof depends on. If it cannot
// translate a construct that a //lean: function uses, it gives an error with
// the source position. Code that no contract reaches is left out, without an
// error, if it cannot be translated (see scope). A package with no contracts
// is strict: each unsupported construct is an error.
package translate

import (
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"maps"
	"path/filepath"
	"slices"
	"sort"
	"strings"
)

// Options control the translation.
type Options struct {
	// Lib translates a copy of a standard library package in std/ into the
	// Go2Lean library: the module Go2Lean.Gen.<Module> and the namespace
	// Go2Lean.<Module>. Only for this repository.
	Lib bool

	// PkgPath is the import path of the package, and ModulePath the path
	// of its Go module. The Lean names of the package come from the path of
	// the package from the root of the module (see PackageNames). Dir sets
	// them with go list. If they are empty, the package is at the root.
	PkgPath, ModulePath string

	// Defect puts a known defect into the translation, to test that the
	// differential test finds it. "lt-as-le" translates < as ≤, and
	// "heap-drop-write" drops each write of the heap. Only for tests.
	Defect string

	// Dir is the directory of the package, used to find its dependencies.
	// Dir sets it. If it is empty, dependencies are type-checked from source.
	Dir string

	// Version is the version of go2lean, for the error messages. If it is
	// empty, the messages say "dev".
	Version string

	// All makes all the code of the package reachable, as if it had no
	// contracts: each unsupported construct is an error. For go2lean needs -all.
	All bool

	// survey says that no proof rests on the result (Needs), so a package
	// with other files with cgo on is accepted.
	survey bool

	// Imported says that another package of the program imports this one.
	// If it has no contracts, it is not strict: it is translated for what
	// the importers reach, and a declaration that does not translate is
	// left out, with the reason, so a use of it is an error in the
	// importer (see depModel; issue #355).
	Imported bool

	// sourcePkgPath is the Go import path of the source package, taken
	// from go list or from the imported package whose source is analysed.
	// It is independent of the caller's Lean layout options.
	sourcePkgPath string

	// exports gives the export data files of the dependencies. A dependency
	// of the package is translated with the exports of the package, which
	// already include all of its own dependencies.
	exports map[string]string

	// modules gives the module path of each dependency, by import path
	// ("" for the standard library). go list fills it with exports.
	modules map[string]string
	// rootModule is the module of the package that the run translates, for a
	// package that it analyses because of that one: ModulePath is the module
	// of the package itself.
	rootModule string
	// source reads the package only for what fmt can call in it (depmodel.go):
	// the code is not prepared for a translation.
	source bool
	// looks has what the run knows of the packages that import the checked one
	// (omitted_importer.go). Each run for a package below it has the same.
	looks *importerLooks
	// noCopies: the nodes of other packages get no copy (copynodes.go), as the run only looks at
	// what the package does with the real ones.
	noCopies bool
	// goPackages gives source directories and all imports, including blank imports.
	goPackages map[string]listedPackage
	// settings are the settings of the go command in Dir.
	settings goSettings

	// depFuncs gives the in-out parameters of the functions of the other
	// packages, by import path and then by funcKey of the function (two
	// methods of two types can have one name). It is shared by all the
	// packages of a run, so that a package is analysed once.
	depFuncs map[string]map[string][]int

	// depDeep gives, by import path and then by funcKey of the
	// function, the parameters that the function can write deep (see
	// deepWrites). It is filled with depFuncs.
	depDeep map[string]map[string]map[int]bool

	// depGrow gives, by import path and then by funcKey of the function, what
	// the function does to the length of its slices (see growth). It is filled
	// with depFuncs.
	depGrow map[string]map[string]*growth

	// depRes gives, by import path and then by funcKey of the function,
	// the parameters whose memory each result can share (see
	// findResShares). It is filled with depFuncs.
	depRes map[string]map[string][]map[int]bool

	// depSum gives, by import path and then by funcKey of the function,
	// the summary of the function (see findSummaries). It is filled with
	// depFuncs.
	depSum map[string]map[string]*funcSummary

	// depPairs gives, by import path, the parts of the results of the
	// functions of the other packages that share memory (pairflow.go).
	depPairs map[string]*shareSums

	// depInputs gives, by import path and then by funcKey of the function,
	// whether the function reads an input (see findInputs). It is filled
	// with depFuncs.
	depInputs map[string]map[string]bool

	// depModels gives what the model of each other package of the program
	// has, by import path (see depModelOf). It is shared as depFuncs is.
	depModels map[string]*depModel

	// depFacts gives the facts of each other package of the program
	// (see depFactsOf). It is shared as depFuncs is.
	depFacts map[factsKey]*depFacts

	// nodeText tells which packages can have a //lean:heap type, by import path
	// (see mayHaveNodes). It is shared as depFuncs is.
	nodeText map[string]bool

	// Session shares the analysis of the dependencies between the
	// packages of one run that are in one module (issue #369). If it is
	// nil, each package analyses its dependencies again. The output is
	// the same.
	Session *Session
	// shared is the part of the session for the module of Dir.
	shared *sharedDeps
}

// Func is a translated function, for the proof stubs and the differential
// test.
type Func struct {
	Name   string   // Lean name: F, or T.M for a method
	Params []string // Lean parameter names, with the receiver first
	// Switches are the indexes in Params of the instances ("_") that say which
	// type a type parameter is, for the type switches of the body, and SwitchDefs
	// the Lean functions that these use (unionswitch.go).
	Switches   []int
	SwitchDefs []string
	Obj        *types.Func                            // the Go function
	omits      func(ty types.Type, field string) bool // the model of the struct ty leaves out its field
	InOut      []int                                  // the slice parameters that it writes (see findInOut)
	HasLoop    bool                                   // the body has a loop
	Trusted    bool                                   // //lean:trusted: no Lean body, and the contract is an axiom
	// Lifted is the name of the Go function that has the function literal that
	// this function is made from, or "" (closurelift.go). The Go package has
	// no function with this name.
	Lifted string
	// NilCopy is the name of the Go function that this function is a copy of,
	// for the calls with nil for a callback, or "" (nilcallback.go). The Go
	// package has no function with this name.
	NilCopy string
	// Input: the function reads an input and runs in GoIO (see inputs.go):
	// a run of the model is (F args).run' {}.
	Input bool
	// Heap: the function uses the heap of the marked types and runs in
	// HeapM (see heap.go): a run of the model is (F args).run' {} too.
	Heap bool
	// Tree: the function takes the value of its caller, to write it through a
	// reflect.Value (reflecttree.go). Its parameter of type any is not a GoAny.
	Tree bool

	// The contract (F.spec), as Lean terms of the parameters: Pre is the
	// precondition, Post the postcondition as a function of the result
	// (fun result => …), MayPanic is //lean:may_panic, and MayBlock is
	// //lean:may_block.
	Pre, Post string
	MayPanic  bool
	MayBlock  bool
	// OnPanic is the condition of the //lean:on_panic lines, or "": the
	// function can panic, and the condition is true if it does.
	OnPanic string
	// Panicking: the function calls recover, so its first parameter in the
	// model, which Go does not have, tells if a defer runs it after a panic
	// (recover.go). Recovers: it goes on after a panic of its body.
	Panicking, Recovers bool
	// Pos is the place of the declaration.
	Pos token.Position
	// Binders are the Lean binders of the parameters (type parameters
	// first), and ResultType the type that the function returns, so that a
	// statement can quantify over the parameters and the result.
	Binders, ResultType string
	// HeapContract: the contract reads the heap (issue #90). Pre and Post
	// then name the heap, and go2lean refute does not decide them.
	HeapContract bool
	// Defs: the //lean:def functions that the contract calls (Lean names).
	Defs []string
	// Cycle has the functions that call each other with this one, for a
	// recursive function (itself too), by their Lean names (recursion.go).
	Cycle []string
	// TypeBinders are the Lean binders of the type parameters of a recursive
	// function, and TypeParams their names ("_" for an instance).
	TypeBinders, TypeParams []string
	// Recurses: the function is recursive, or it reaches a function of the
	// program that is.
	Recurses bool
}

// PlainCall gives the Lean function that a call of fn that is not deferred
// calls: recover gives nil in it.
func (fn Func) PlainCall() string {
	if fn.Panicking {
		return fn.Name + " false"
	}
	return fn.Name
}

// Result is the translation of one Go package.
type Result struct {
	Names        // the Lean modules and the namespace
	Gen   string // the content of the generated file, <pkg>_gen.lean
	Funcs []Func // the functions, in dependency order

	Package *types.Package
	Structs []*types.TypeName // the struct types, in the order of the model
	Deps    []Dep             // the other packages of the program that it calls
	// Program are the packages of the program that the package imports, also through
	// another one, with their names in Lean.
	Program []Dep
	Systems []string // the //lean:system functions: S.system is the state machine
	// SystemRuns has, for each of Systems, what the differential test needs
	// to run it in Go.
	SystemRuns []SystemRun
	// Terminating are the systems with //lean:terminates: every execution
	// ends with each goroutine at its end.
	Terminating []string
	// Always are the //lean:always conditions of the systems.
	Always []Always
	// Any are the dynamic types of GoAny (see dyn.go), if the model uses it:
	// the cases that have a value, with the Go type of each. The differential
	// test makes inputs of type any from them.
	Any []AnyCase
	// State reports persistent state across calls, such as mutable globals
	// or imported package state. The differential test runs successive
	// calls from one Mem, as Go does. MemName is its Lean name.
	State   bool
	MemName string
	// Unicode are the models that the code uses whose results depend on the
	// Unicode tables (TargetUnicode); see toolchain.go.
	Unicode []string
	// ExportedVars are the exported package-level variables that the model
	// takes as constants: no package of the module writes them, and the
	// model assumes that no package outside it does (issue #721).
	ExportedVars []string
	// OmittedFields are the fields that the model of their struct leaves out: T.f (the
	// reason).
	OmittedFields []string
	// HasOmitted tells if a type has such a field in it, at any depth, also one of another
	// package.
	HasOmitted func(types.Type) bool

	// kept and why are what the model has and why it leaves out the
	// others (see depModel).
	kept map[string]bool
	why  map[string]string
	// capTaint gives the functions that can reach a slice expression with
	// an upper bound that can be more than the length, and capHidden those
	// where the model can lose the error of one (reslice.go). readTaint gives
	// those that can reach assembly with a //lean:reads line: capTaint has them too.
	capTaint, capHidden, readTaint map[string]bool
	// anyMaps gives the functions that can reach an operation on a map[any]V (anymap.go).
	anyMaps map[string]bool
	// dispatched gives the methods of interfaces that the model has, as T.M (iface.go).
	dispatched map[string]bool
	// sortTaint gives the functions that can reach a sort with a less or
	// cmp function, and unixTaint those that can reach time.Unix (sortpanic.go).
	sortTaint, unixTaint map[string]bool
	// stopTaint gives the functions that can reach code that need not return, and
	// orderTaint those that can reach an operand that panics before it (panicorder.go).
	stopTaint, orderTaint map[string]bool
	// deferTaint gives the functions that can reach a deferred call that Go
	// runs after a panic, and the model does not (recover.go).
	deferTaint map[string]bool
	// recTaint gives the functions that can reach a recursive function
	// (recursion.go).
	recTaint map[string]bool
	// recovers gives the functions that call recover (recover.go).
	recovers map[string]bool
}

// A Dep is another package of the program that a package calls.
type Dep struct {
	Path string // the import path
	Names
}

// An AnyCase is a dynamic type of an any: the case of GoAny of a basic type, or the
// Lean name of the form (AnyForm) of a named type, and the Go type.
type AnyCase struct {
	Ctor string
	Type types.Type
	// ID is the name of a named type in an any (anyID).
	ID string
}

// To gives the Lean function that puts a value of the type in an any.
func (c AnyCase) To() string { return anyTo(c.Ctor) }

// Error is a translation error at a source position.
type Error struct {
	Pos token.Position
	at  token.Pos // the place in the text that was translated, if known
	Msg string

	// Kind is NoModel for a library function, type or variable with no
	// model, OtherModule for a use of a package of another module, and
	// Unsupported for a construct that the translator does not support.
	// Else it is empty.
	Kind string
	// Name is the function, type or variable ("strings.Fields") for
	// NoModel and OtherModule, and the construct ("channels") for
	// Unsupported.
	Name string
	// Issue is the open GitHub issue that adds it, or 0.
	Issue int
	// Rule is, for an Unsupported construct that shares memory, the rule
	// of docs/design/shared-memory.md that would accept the use (RuleAlias
	// and the others, see shared.go). Else it is empty.
	Rule string
	// Cause is, for a cascade, the earlier error of the same function that
	// it follows from: a name that has no value in the model because the
	// statement that sets it did not translate (go2lean needs counts it
	// with its cause). Else it is nil. Only NeedsPackage sets it.
	Cause *Error
	// file is the name of the file in the text, if it is not the last part of
	// the one of Pos: for a file of another package (sysFile).
	file string
}

// The kinds of Error.
const (
	NoModel     = "no-model"
	Unsupported = "unsupported"
	// OtherModule is a use of a package of another module, which go2lean
	// does not translate (issue #78).
	OtherModule = "other-module"
	// Internal is a failure of go2lean itself, not a missing feature.
	Internal = "internal"
)

func (e *Error) Error() string {
	name := e.file
	if name == "" {
		name = filepath.Base(e.Pos.Filename)
	}
	return fmt.Sprintf("%s:%d:%d: %s", name, e.Pos.Line, e.Pos.Column, e.Msg)
}

// Dir translates the Go package in dir. Test files are not read.
func Dir(dir string, opts Options) (*Result, error) {
	srcs, opts, err := Load(dir, opts)
	if err != nil {
		return nil, err
	}
	return Sources(srcs, opts)
}

// Load reads the Go files of the package in dir, and gives the options to
// translate them with Sources, many times: Sources then does not run the go
// command again. go2lean mutate translates each mutant of a package with
// them. The calls of Sources with these options must not run at one time.
func Load(dir string, opts Options) (map[string][]byte, Options, error) {
	srcs, err := readDir(dir)
	if err != nil {
		return nil, opts, err
	}
	opts.Dir = dir
	if err := loadPackages(&opts); err != nil {
		return nil, opts, err
	}
	return srcs, opts, nil
}

// Sources translates one package, given as a map from file name to source.
func Sources(srcs map[string][]byte, opts Options) (res *Result, err error) {
	t, err := check(srcs, opts)
	if err != nil {
		return nil, err
	}
	defer func() {
		if r := recover(); r != nil {
			res, err = nil, t.internalError(r)
		}
	}()
	return t.run()
}

// internalError makes the error for a panic of the translator: the position
// of the declaration that it translated, and the reason.
func (t *translator) internalError(r any) error {
	where := ""
	if t.cur != nil {
		where = " at " + t.fset.Position(t.cur.Pos()).String()
	}
	return fmt.Errorf("internal error%s: %v (a bug of go2lean: please open an issue)", where, r)
}

// typesPath gives the path that the type checker gives the package. The
// package's own functions and types have it, and the translator tells the
// ones of the standard library by their path: with the name of the package
// as its path, a method As of a local package errors was errors.As (issue
// #841). So it is the import path. The go command does not build a package of
// a module that has the path of a package of the standard library. If the
// import path is not known, it is the name of the package, or, for a name
// that is a path of the standard library, a path that no package has.
func typesPath(sourcePath, pkgName string) string {
	switch {
	case sourcePath != "":
		return sourcePath
	case isStdPath(pkgName):
		return "local.invalid/" + pkgName
	}
	return pkgName
}

// checkTypes type-checks the package. The reader of export data panics on
// the export data of a newer Go; that panic is an error that says how to
// fix it.
func checkTypes(conf *types.Config, pkgPath string, fset *token.FileSet, files []*ast.File, info *types.Info, dir string) (pkg *types.Package, err error) {
	defer func() {
		if r := recover(); r != nil {
			if !strings.Contains(fmt.Sprint(r), "export data") {
				panic(r)
			}
			pkg, err = nil, exportDataError(r, dir)
		}
	}()
	return conf.Check(pkgPath, fset, files, info)
}

// check parses and type-checks one package and makes a translator for it.
func check(srcs map[string][]byte, opts Options) (*translator, error) {
	if opts.exports == nil && opts.Dir != "" {
		if err := loadPackages(&opts); err != nil {
			return nil, err
		}
	}
	fset := token.NewFileSet()
	if opts.shared != nil {
		fset = opts.shared.fset
		if opts.looks == nil {
			if opts.shared.looks == nil {
				opts.shared.looks = &importerLooks{}
			}
			opts.looks = opts.shared.looks
		}
	}
	if opts.looks == nil {
		opts.looks = &importerLooks{}
	}
	names := make([]string, 0, len(srcs))
	for n := range srcs {
		names = append(names, n)
	}
	sort.Strings(names)
	var files []*ast.File
	diskFiles := map[string]*token.File{}
	pkgName := ""
	for _, n := range names {
		f, err := parser.ParseFile(fset, n, noLineDirectives(srcs[n]), parser.ParseComments)
		if err != nil {
			return nil, err
		}
		files = append(files, f)
		diskFiles[n] = fset.File(f.FileStart)
		pkgName = f.Name.Name
	}
	// The contract built-ins (forall, exists, ==>, old, perm) are rewritten
	// to calls of these functions, so that go/types can check contracts.
	bf, err := parser.ParseFile(fset, builtinsFile, "package "+pkgName+"\n"+contractBuiltins, 0)
	if err != nil {
		return nil, err
	}
	files = append(files, bf)
	written := files // the rewrites below give new files
	newInfo := func() *types.Info {
		return &types.Info{
			Types:  map[ast.Expr]types.TypeAndValue{},
			Defs:   map[*ast.Ident]types.Object{},
			Uses:   map[*ast.Ident]types.Object{},
			Scopes: map[ast.Node]*types.Scope{},

			Selections: map[*ast.SelectorExpr]*types.Selection{},
			Instances:  map[*ast.Ident]types.Instance{},
			Implicits:  map[ast.Node]types.Object{},
		}
	}
	info := newInfo()
	pkgPath := typesPath(opts.sourcePkgPath, pkgName)
	conf := types.Config{Importer: newImporter(fset, &opts)}
	// The other packages of the module, for a concurrent program (sysdeps.go).
	deps := newSysDeps(srcs, &opts, fset, conf.Importer, func(path string, files []*ast.File, imp types.Importer) (*types.Package, *types.Info, error) {
		depInfo := newInfo()
		depPkg, err := checkTypes(&types.Config{Importer: imp}, path, fset, files, depInfo, opts.Dir)
		return depPkg, depInfo, err
	})
	if deps != nil {
		conf.Importer = deps
	}
	pkg, err := checkTypes(&conf, pkgPath, fset, files, info, opts.Dir)
	if err != nil {
		return nil, err
	}
	// A call with nil for a callback has a callee without the code for one (nilcallback.go).
	var nilCopies map[string]string
	if !opts.source {
		if nfiles, nsrcs, copies := expandNilCalls(fset, info, files, srcs); copies != nil {
			nilInfo := newInfo()
			nilConf := conf
			nilConf.DisableUnusedImportCheck = true
			if nilPkg, err := checkTypes(&nilConf, pkgPath, fset, nfiles, nilInfo, opts.Dir); err == nil {
				pkg, info, files, srcs, nilCopies = nilPkg, nilInfo, nfiles, nsrcs, copies
			}
		}
	}
	// Function literals that change the variables around them, and that the
	// code only calls, become functions (closurelift.go, closurearg.go).
	pkg, info, files, _, lifted := liftLits(fset, pkg, info, files, srcs, func(files []*ast.File) (*types.Package, *types.Info, error) {
		liftedInfo := newInfo()
		liftedConf := conf
		liftedConf.DisableUnusedImportCheck = true
		liftedPkg, err := checkTypes(&liftedConf, pkgPath, fset, files, liftedInfo, opts.Dir)
		return liftedPkg, liftedInfo, err
	})
	// The nodes of another package of the module get a copy in this one (copynodes.go).
	var copies *nodeCopies
	pkg, info, files, copies = copyNodes(fset, pkg, info, files, &opts, func(path string, files []*ast.File) (*types.Package, *types.Info, error) {
		copyInfo := newInfo()
		copyConf := conf
		copyConf.DisableUnusedImportCheck = true
		copyPkg, err := checkTypes(&copyConf, path, fset, files, copyInfo, opts.Dir)
		return copyPkg, copyInfo, err
	})
	// The address of a node in a node is a pointer in the node (innernode.go).
	inner, undoInner := lowerInnerNodes(fset, pkg, info, files)
	if undoInner != nil {
		loweredInfo := newInfo()
		loweredConf := conf
		loweredConf.DisableUnusedImportCheck = true
		if loweredPkg, err := checkTypes(&loweredConf, pkgPath, fset, files, loweredInfo, opts.Dir); err == nil {
			pkg, info = loweredPkg, loweredInfo
		} else {
			undoInner(err)
		}
	}
	// Lower immediate field access before any reflection handles or alias
	// information are observed. A second Go type check validates the exact
	// field selection and scalar conversions introduced by the lowering.
	if opts.source {
	} else if undo := lowerLocalReflectFields(pkg, info, files, opts.sourcePkgPath); undo != nil {
		loweredInfo := newInfo()
		loweredConf := conf
		loweredConf.DisableUnusedImportCheck = true
		if loweredPkg, err := checkTypes(&loweredConf, pkgPath, fset, files, loweredInfo, opts.Dir); err == nil {
			pkg, info = loweredPkg, loweredInfo
		} else {
			undo()
		}
	}
	// A write through a pointer that a new struct holds comes before the store
	// (storenew.go).
	if undo := lowerStoreInNew(info, files); undo != nil {
		loweredInfo := newInfo()
		loweredConf := conf
		loweredConf.DisableUnusedImportCheck = true
		if loweredPkg, err := checkTypes(&loweredConf, pkgPath, fset, files, loweredInfo, opts.Dir); err == nil {
			pkg, info = loweredPkg, loweredInfo
		} else {
			undo()
		}
	}
	// The address of a variable that nothing uses again is a new pointer
	// (lastaddress.go).
	if undo := lowerLastAddress(pkg, info, files); undo != nil {
		loweredInfo := newInfo()
		loweredConf := conf
		loweredConf.DisableUnusedImportCheck = true
		if loweredPkg, err := checkTypes(&loweredConf, pkgPath, fset, files, loweredInfo, opts.Dir); err == nil {
			pkg, info = loweredPkg, loweredInfo
		} else {
			undo()
		}
	}
	// An embedded struct is a field with a name (embed.go), before any analysis.
	// An embedded error or pointer gets wrappers for its methods too, if the new
	// code has the right types.
	var embeds *embedLowering
	for _, methods := range []bool{true, false} {
		var undoEmbeds func()
		if embeds, undoEmbeds = lowerEmbedded(pkg, info, files, methods); undoEmbeds == nil {
			break
		}
		loweredInfo := newInfo()
		loweredConf := conf
		loweredConf.DisableUnusedImportCheck = true
		if loweredPkg, err := checkTypes(&loweredConf, pkgPath, fset, files, loweredInfo, opts.Dir); err == nil {
			pkg, info = loweredPkg, loweredInfo
			break
		}
		undoEmbeds()
		embeds = nil
	}
	// An assertion of an error to an interface of the package (errassert.go).
	var asserts *errAsserts
	if !opts.source {
		var undo func()
		if asserts, undo = lowerErrAsserts(pkg, info, files); undo != nil {
			loweredInfo := newInfo()
			loweredConf := conf
			loweredConf.DisableUnusedImportCheck = true
			if loweredPkg, err := checkTypes(&loweredConf, pkgPath, fset, files, loweredInfo, opts.Dir); err == nil {
				pkg, info = loweredPkg, loweredInfo
			} else {
				undo()
				asserts = nil
			}
		}
	}
	for _, f := range files {
		dropEndBreaks(f)
		derefArrayIndexes(f, info)
	}
	memory := asmMemory(info, files)
	// A trusted function with no body calls the assembly (asm.go).
	var asmErrs []*asmError
	if !opts.source {
		var undo func()
		if undo, asmErrs = lowerAsm(info, files); undo != nil {
			loweredInfo := newInfo()
			loweredConf := conf
			loweredConf.DisableUnusedImportCheck = true
			if loweredPkg, err := checkTypes(&loweredConf, pkgPath, fset, files, loweredInfo, opts.Dir); err == nil {
				pkg, info = loweredPkg, loweredInfo
			} else {
				undo()
			}
		}
	}
	// Labels and goto become loops (jumps.go), before any analysis: a second
	// Go type check gives the types of the new bodies.
	jumps := &jumpInfo{}
	if !opts.source {
		var undo func(error)
		if jumps, undo = lowerJumps(pkg, info, files); undo != nil {
			loweredInfo := newInfo()
			loweredConf := conf
			loweredConf.DisableUnusedImportCheck = true
			if loweredPkg, err := checkTypes(&loweredConf, pkgPath, fset, files, loweredInfo, opts.Dir); err == nil {
				pkg, info = loweredPkg, loweredInfo
			} else {
				undo(err)
			}
		}
	}
	// A type switch on a type parameter is an if on the same pointer, before
	// any analysis (unionswitch.go).
	unions := &unionSwitches{}
	if !opts.source {
		unions = lowerUnionSwitches(pkg, info, files)
	}
	if opts.depFuncs == nil {
		opts.depFuncs = map[string]map[string][]int{}
	}
	if opts.depDeep == nil {
		opts.depDeep = map[string]map[string]map[int]bool{}
	}
	if opts.depGrow == nil {
		opts.depGrow = map[string]map[string]*growth{}
	}
	if opts.depRes == nil {
		opts.depRes = map[string]map[string][]map[int]bool{}
	}
	if opts.depSum == nil {
		opts.depSum = map[string]map[string]*funcSummary{}
	}
	if opts.depPairs == nil {
		opts.depPairs = map[string]*shareSums{}
	}
	if opts.depInputs == nil {
		opts.depInputs = map[string]map[string]bool{}
	}
	if opts.depModels == nil {
		opts.depModels = map[string]*depModel{}
	}
	if opts.depFacts == nil {
		opts.depFacts = map[factsKey]*depFacts{}
	}
	if opts.nodeText == nil {
		opts.nodeText = map[string]bool{}
	}
	if deps != nil {
		deps.mergeInto(info)
	}
	t := &translator{
		sysDeps: deps,
		imp:     conf.Importer,
		csv:     newCsvInfo(),
		json:    newJsonInfo(),
		flagMut: newFlagMutInfo(),
		fset:    fset,
		files:   files,
		written: written,
		pkg:     pkg,
		info:    info,
		opts:    opts,
		used:    map[*ast.CommentGroup]bool{},
		lifted:  lifted,
		jumps:   jumps,
		unions:  unions,

		nilCopies: nilCopies,
		embedLow:  embeds,
		inner:     inner,
		copies:    copies,
		asserts:   asserts,

		goVersion: opts.goVersion(),
		diskFiles: diskFiles,
	}
	if opts.source {
		return t, nil
	}
	for _, e := range asmErrs {
		if e.what == "" {
			t.errorf(e.at.Pos(), "%s", e.msg)
		} else {
			t.unsupportedFix(e.at, e.what, e.msg, e.fix)
		}
	}
	for _, e := range memory {
		t.unsupportedFix(e, "memory that a function with no body returns",
			"memory that a function with no body returns: another result, or a variable, can hold the same memory, and the model does not know that they share it",
			"Have it write a slice that it gets, or call it in a //lean:trusted function that returns a copy.")
	}
	// The types marked //lean:heap (issue #90): a pointer to one is an
	// address, which no rule of the value model follows.
	t.markHeapTypes()
	// The tables from a sync.Pool (pool.go), before any analysis of the package.
	t.rewritePools()
	// The slices with no room past their length (fullslice.go), before
	// rewriteAliases removes the statements that say so.
	t.findFullSlices()
	// Aliases to a known place become the place (issue #86), before any
	// analysis of the package.
	t.rewriteAliases()
	// A range over slices.All(s) and the like is the loop over s (seqrange.go).
	t.rewriteSeqRanges()
	t.rewriteDepFuncs()
	t.writeStringArgs()
	return t, nil
}

// goVersion gives the Go version of the module of the package ("go1.21"), or
// "" if it is not known. go list gives 1.16 for a module with no go line.
func (o *Options) goVersion() string {
	m := o.goPackages[o.sourcePkgPath].Module
	if m == nil {
		return ""
	}
	return "go" + m.GoVersion
}

type translator struct {
	treeAt     *ast.CallExpr              // the first write through a reflect.Value (reflecttree.go)
	treeIn     string                     // the function of treeAt
	treeParams map[*types.Var]bool        // the parameters of type any of such a package
	stringArgs []stringArg                // the arguments of fmt that are calls of String (stringarg.go)
	innerMoves map[*ast.ForStmt]innerMove // the inner loops that move the index of an outer one (scanmeasure.go)
	// errConds are the error types with a //lean:requires on Error or Unwrap,
	// errCondWhy why one cannot have it, and errPre the preconditions of the
	// methods (errcond.go).
	errConds   map[*types.TypeName]bool
	errCondWhy map[*types.TypeName]string
	errPre     map[*types.Func]*errPre
	imp        types.Importer         // reads the packages that the package imports, directly or not
	nilFacts   *nilFacts              // the slices that s == nil has a model for (slicenil.go)
	comp       map[*types.Func]int    // the strongly connected set of calls of each function (findCycles)
	lifted     map[string]*liftedFunc // the functions made from function literals (closurelift.go)
	nilCopies  map[string]string      // the functions made for calls with nil, and their originals (nilcallback.go)
	jumps      *jumpInfo              // the loops made from labels and goto (jumps.go)
	fullSlices map[types.Object]bool  // the slices with no room past their length (fullslice.go)
	readFields map[*types.Var]bool    // the fields with //lean:reads, once computed (readfield.go)
	pools      *poolInfo              // the tables from a sync.Pool (pool.go)
	unions     *unionSwitches         // the type switches on a type parameter (unionswitch.go)
	asserts    *errAsserts            // the functions for c, ok := err.(I) (errassert.go)
	copies     *nodeCopies            // the nodes of other packages that have a copy (copynodes.go)
	inner      *innerNodes            // the nodes in a node that are pointers now (innernode.go)
	embedLow   *embedLowering         // the embedded structs that have a name now (embed.go)
	stdBuild   map[string]stdBuild    // the result of stdBuilds, once computed
	urlLimit   *string                // the result of urlLimitIn, once computed
	setGODEBUG *string                // the result of changesGODEBUG, once computed
	pages      map[types.Object]bool  // the embedded files that HTTP handlers write (syshttppage.go)
	httpJSON   *httpJSON              // the calls of json.Marshal in HTTP handlers (syshttpjson.go)
	json       *jsonInfo              // the calls of encoding/json that the model has (json.go)
	flagMut    *flagMutInfo           // the registrations and Parse of local flag sets that the model has (flagset.go)
	csv        *csvInfo               // the idioms of encoding/csv (csv.go)
	// noErrType has the error types whose ErrType instance is not written yet, while run writes
	// the functions: Lean rejects a use of one there (issue #1679). noErrSaid has the places
	// with that error.
	noErrType map[*types.TypeName][]*types.Func
	noErrSaid map[token.Pos]bool
	// errSliceWhy is errSliceProblem for each slice type that it looked at.
	errSliceWhy map[*types.TypeName]string
	// sumsFor is the function that findSummaries looks at (keeps.go).
	sumsFor *ast.FuncDecl
	// unionNeeds has the instances of unionNeedsOf, once computed.
	unionNeeds map[*types.Func][]unionNeed
	// flagSiteList and flagUseMap are the facts of flagcheck.go, once computed.
	flagSiteList *[]flagSite
	flagUseMap   map[types.Object][]flagUse
	// fmtTypes are the named types of the program that fmt can print (fmtformat.go).
	fmtTypes *[]*types.Named
	// fmtMethodTypes are the types of methodTypes, once computed.
	fmtMethodTypes *[]methodType
	// handOut are the functions of findHandOut.
	handOut map[*types.Func]flow
	// implementersOf are the results of implementers.
	implementersOf map[implementersKey][]methodType
	// depImplementersOf has the results of depImplementers, and ifaceKeys those
	// of ifaceKey; ifaceIDs is ifaceKeys with the ids of the methods.
	depImplementersOf map[string][]depImplementer
	ifaceKeys         map[*types.Interface]string
	ifaceIDs          map[*types.Interface]string
	// localTypes are the types of other packages that this one does not see
	// (depLocalTypes), once computed.
	localTypes *[]localType
	// panics has the answers of canPanic, and varies those of textVaries.
	panics map[*types.Func]*string
	varies map[*types.Func]*string
	// varWrites is the result of findVarWrites, once computed.
	varWrites map[*types.Var]string
	// localUse is the result of localUses, and stdErrWrites the one of
	// programWritesStd, once computed.
	localUse     map[types.Object]*localUse
	fmtOrigin    ast.Expr // the expression with unknown values of an argument of a print (originText)
	stdErrWrites *stdWrites
	// trustedBody: checkFmtHooks checks the body of a function with //lean:trusted.
	trustedBody bool
	// nodeParents has the node around each node of the declaration nodeDecl
	// (nodeParent, fmtlast.go).
	nodeParents map[ast.Node]ast.Node
	hasSystem   bool // the package has a //lean:system function
	nodeDecl    ast.Decl
	// errCallEffect is the result of errorCallEffect, once computed.
	errCallEffect *string
	treeCalls     map[string]string // treeCallEffect, by the function of package errors

	// libraryValues are the types of the functions of the library that the code of the
	// package uses as values (canBeLibrary).
	libraryValues *[]types.Type
	behind        map[*types.Func]bool // libraryBehind
	// pkgImports are the results of importsOf, by import path.
	pkgImports map[string][]*types.Package
	fmtWhy     string
	fmtDecls   map[types.Object]*ast.FuncDecl
	fmtPure    map[purityKey]*purity
	// fmtNoIface makes a call of a method of an interface, and a print of a
	// value that can hold an interface, impure: set when the purity is for
	// another package, which can see types that this one does not
	// (depPurity).
	fmtNoIface bool
	// fmtStack is the functions whose purity is being decided, outermost
	// first, and fmtShrink tells if the call that is being checked is an
	// Error call on an error field of the receiver (fmtpure.go).
	fmtStack  []purityKey
	fmtShrink bool
	// fmtFree is on for a print whose text the model does not know, which can
	// run a Format method (fmtfree.go). fmtFreePure is fmtPure for it, fmtVerb the
	// verb of the print, and fmtFrame the function that is being decided.
	// fmtStd tells that a walk of fmtReach went through a value of the standard
	// library, which prints with verbs of its own.
	fmtFree     bool
	fmtFreePure map[purityKey]*purity
	fmtVerb     int64
	fmtFrame    *fmtFrame
	fmtStd      bool
	// genText is the Lean text of the declarations, for needs (needs.go).
	genText string
	// sortTaint is the set of the functions of the package that reach a
	// sort with a less or cmp function (sortpanic.go), once it is computed.
	// unixTaint is the set of those that reach time.Unix.
	sortTaint, unixTaint map[types.Object]bool
	// stopTaint and orderTaint are those of orderTainted (panicorder.go).
	stopTaint, orderTaint map[types.Object]bool
	// deferTaint is the set of the functions of the package that reach a
	// defer that panicDefers finds (recover.go), once it is computed.
	deferTaint map[types.Object]bool
	// declNodes, declUsers and declDepUses are the declarations of the
	// package and their uses (declGraph in reslice.go).
	declNodes   map[types.Object]ast.Node
	declUsers   map[types.Object][]types.Object
	declDepUses map[types.Object][]types.Object
	// rec gives the cycle of each recursive function of the package, and
	// recTaint the functions that reach one, once computed (recursion.go).
	rec      map[*types.Func]*recCycle
	recTaint map[types.Object]bool
	// capTaint is the set of the functions of the package that reach a
	// reslice, and capHidden of those where the model can lose its error
	// (reslice.go), once they are computed. readTaint is the set of those that
	// reach assembly with a //lean:reads line (findReadTaint).
	capTaint, capHidden, readTaint map[types.Object]bool
	// capTypeMethods gives the methods of each type of the package.
	capTypeMethods map[types.Object][]types.Object
	fset           *token.FileSet
	files          []*ast.File
	written        []*ast.File // files before a rewrite, such as that of closurearg.go
	pkg            *types.Package
	info           *types.Info
	opts           Options
	// always are the //lean:always conditions of the systems (system.go).
	always  []Always
	sysRuns []SystemRun // the systems, for the differential test
	// The function literals of the systems, the functions of the package,
	// and the variables that are shared memory (sysshared.go).
	sysNamed           map[types.Object]*ast.FuncLit
	sysLits            map[*ast.FuncLit]*ast.FuncDecl
	sysLitOf           map[*ast.FuncDecl]*ast.FuncLit
	flagDefaultRisk    *bool          // cached result of the program scan for PrintDefaults
	stdSentinelWrites  *string        // the result of findStdSentinelWrite, once computed
	contextErrsChecked bool           // contextErrChanges has looked at the package
	httpErrsChecked    bool           // httpErrChanges has looked at the package
	httpEnvChecked     bool           // httpEnvChanges has looked at the package
	sysHTTP            sysHTTPProgram // checked local HTTP servers
	sysTimers          sysTimers      // the timers of time.AfterFunc (sysafterfunc.go)
	sysDeps            *sysDeps       // the functions of the other packages of the module, for a concurrent program (sysdeps.go)
	sysDone            bool           // the concurrent program calls the method Done of a context
	sysByObj           map[types.Object]*ast.FuncDecl
	sysCells           map[types.Object]bool
	sysAssigned        map[types.Object]bool
	sysFlat            map[types.Object]bool // struct variables with one local for each field
	sysGoParam         map[types.Object]bool // the parameters of the functions that the program only starts with go
	sysGiven           map[types.Object]bool // the variables that a goroutine gets: a capture, or a slice or a map in a go statement
	sysParamObj        map[types.Object]bool // the parameters of the functions of a system
	sysStrings         map[string]int        // the number of each string constant
	sysNilPtr          bool                  // the concurrent program has a map of pointers to structs, so a pointer can be nil (sysmapptr.go)
	sysText            bool                  // the concurrent program builds text (sysunknown.go), or has a server, whose errors are unknown
	sysBuiltString     bool                  // the program can build an unknown string
	errs               []*Error
	cur                ast.Node                   // the declaration that is translated now, for internal errors
	scope              *scope                     // which declarations must be translated
	used               map[*ast.CommentGroup]bool // //lean: comment groups that were read

	funcNames map[string]bool // package-level function names
	pkgNames  map[string]bool // the cache of packageNames; a change of funcNames clears it

	// backwardRanges are direct ranges over slices.Backward after rewriting.
	backwardRanges map[*ast.RangeStmt]bool

	// shared are the facts about each function body that the rules of
	// shared memory use (see shared.go).
	shared map[*ast.FuncDecl]*sharedFacts
	// aliasChecks are the reads of a place that rewriteAliases puts where
	// an alias was declared, so that the model panics where Go panics. They
	// copy nothing.
	aliasChecks map[ast.Stmt]bool
	// aliasRule gives, for an alias that rewriteAliases does not rewrite,
	// the rule of shared memory that would accept it.
	aliasRule map[*types.Var]string
	// shareSums are the parts of the results of each function of the package
	// that share memory, pkgPairs the pairs of the variables of the package,
	// and ifaceNames the methods of the interfaces (pairflow.go).
	shareSums  *shareSums
	pkgPairs   shareState
	ifaceNames map[string]bool
	// ifaceOthers are the methods of the interfaces with no model (calledByInterface).
	ifaceOthers map[string]bool
	// aliasPlace gives the place of each alias that rewriteAliases
	// rewrote, as text, for the error of a contract that names the alias.
	aliasPlace map[types.Object]string
	// moves has the parameters that move into a local struct, by the body of the
	// function (movestruct.go).
	moves map[*ast.BlockStmt]*structMove

	// sortTypes are the named slice types with Len, Less and Swap in the
	// standard form, for sort.Sort and sort.Stable (see sorttype.go).
	sortTypes      map[*types.TypeName]*sortType
	sortLessActive map[*sortType]bool

	// goVersion is the Go version of the module ("go1.24"), or "".
	goVersion string
	// diskFiles are the files as they are on the disk, by name (sourcePlace).
	diskFiles map[string]*token.File

	// typeSubst and monoSuffix are the instance of a generic function with
	// union constraints that is translated now (see mono.go).
	typeSubst  map[*types.TypeParam]types.Type
	monoSuffix string

	// pkgVarNames are the package-level variables that no function changes:
	// constants in the model, with their Lean names.
	pkgVarNames map[types.Object]string
	// extWrites are the variables of the package that another package of
	// the module can write, with the place (extwrites.go, issue #721).
	extWrites map[string]extWrite

	// sentinels are the package-level variables with an errors.New value
	// (see errors.go).
	sentinels map[types.Object]bool
	// kept gives the value of each variable that condSplitter.tuple makes.
	kept map[types.Object]ast.Expr
	// omitted has the fields that the model of a struct leaves out, with the reasons, by the
	// name of the struct (omitted_field.go).
	omitted map[string]map[string]string
	// aliases gives the identity of the sentinel that the value of an error variable of
	// the package names (sentinelAlias).
	aliases map[types.Object]string

	// initWritten are the package-level variables that an init function
	// writes, and initSpecs their declarations: their values are the
	// result of the init functions (see vars.go).
	initWritten map[types.Object]bool
	initSpecs   []*ast.ValueSpec

	// impls gives, for each interface of the package, the struct types of
	// the package that implement it. See interfaceDecl.
	impls      map[*types.TypeName][]*types.TypeName
	dispatched map[string]bool

	// selfTypes has the results of containsItself.
	selfTypes map[types.Type]bool
	// usesAny is set when the translation needs the type GoAny (see dyn.go);
	// noAny makes `any` an error: in a struct or a named type, where GoAny
	// (which has a case for each struct) cannot be used.
	// heapAnyType is the result of heapAny, once heapAnyKnown.
	heapAnyType    string
	heapAnyKnown   bool
	usesAny, noAny bool
	// anyForms are the forms of the named types in an any, and anyFormText their
	// definitions, each after those that it uses (anyNamedForm).
	anyForms    map[*types.TypeName]anyFormDef
	anyFormText string
	// anyStructs and anyNamed are the struct types and the named types of the package that
	// translated, in this order: GoAny has a case for each (see anyCases).
	anyStructs, anyNamed []*types.TypeName

	// ns is the type whose namespace Lean opens in the declaration that is
	// translated now: the struct of a structure, the receiver of a method
	// (see qualified).
	ns *types.Named

	deps map[string]*types.Package // the other packages that are used, by import path
	libs map[string]bool           // Lean modules of the packages in std/ that are used

	// inout gives, for each function, the indexes of its slice parameters
	// that it writes. The Lean function returns their final values after
	// its results. See findInOut.
	inout map[*types.Func][]int
	// paramUses is what each function can do with the memory of its
	// parameters (trustedbody.go), if the package has a trusted function.
	paramUses map[*types.Func][]memUse
	writers   map[*types.Func]bool             // findWriters (trustedgive.go)
	stateful  map[*types.Func]bool             // findStateful (trustedstateful.go)
	typeArgs  bool                             // there, a type parameter can be a function type
	otherPtrs map[types.Type][]*types.TypeName // otherPointers (trustedstate.go)
	// openMethods is of opensMethod.
	openMethods map[string][]types.Type
	// marked are the types of markedTypes, progImports the packages of
	// programImports, and methodsNamed the methods of namedMethods, once
	// computed.
	marked       *[]*types.TypeName
	progImports  *[]*types.Package
	nodeImports  *[]*types.Package // see importsWithNodes
	methodsNamed map[string][]*types.Func
	unequalArgs  map[*types.TypeParam]*unequalArg // of unequalArgOf
	ifaceConvs   map[*types.TypeName][]ifaceConv  // of noCase
	ifaceParams  map[*types.TypeParam]bool        // the type parameters of findArgConvs
	boxedParams  map[*types.TypeParam]bool        // the type parameters that code converts to an interface
	retyping     map[*types.Func]bool             // of retypes
	forging      map[*types.Func]forged           // forges
	forgingSigs  map[string]forged                // the types of the functions of forging that have a place
	lateFuncs    map[*types.Func]bool             // of findLateFuncs
	findingLate  bool                             // findLateFuncs runs
	readerGivers map[*types.Func]bool             // of givesReader
	readerErrors uint8                            // see errorHasReader
	acquiring    map[*types.Func]bool             // of acquires
	waiting      map[bool]map[*types.Func]string  // of canWaitIf
	acquireGiven map[*types.Func]acquireFrom      // of acquiresGiven
	waitGiven    map[*types.Func]acquireFrom      // of waitsGiven
	waitStored   *bool                            // of storesWait
	otherWaits   map[ast.Node]*types.Func         // of waitsElsewhere
	syncGiven    map[*types.Func]acquireFrom      // of givesSync
	wordLoads    uint8                            // of loadsWords: 0 is not known, 1 yes, 2 no
	zeroVars     map[types.Object]bool            // the variables of valueSources that start with their zero value
	steppedVars  map[types.Object]bool            // those with u += n
	textWrites   map[ast.Expr]bool                // of findTextBytes
	textBytes    map[*types.Func]bool
	texts        *textMakers           // of sharedTexts, or nil before it ran
	initValues   *ast.FuncDecl         // of initCode
	nodeInst     *bool                 // nodeInstance, or nil before it ran
	initNames    map[*ast.Ident]bool   // the names in initValues that are not in the files
	textParams   map[*types.Var]memUse // of textParam
	// held has the results of heldOf, and fmtMethodsOf those of fmtMethods.
	held         map[types.Type]*typeHeld
	fmtMethodsOf map[types.Type][]*types.Selection
	// asked gets the functions whose uses the body that findParamUses runs
	// asks for, and nil if it asks for those of each method. allUses has the
	// uses of all the methods (methodUses).
	asked    map[*types.Func]bool
	allUses  map[bool]memUse
	bodyRuns int // the bodies that findParamUses ran, for the tests
	// importsLeak is the result of importsLeaky, once computed.
	importsLeak *bool
	// stateUses is what each function can do to the state (trustedstate.go),
	// for the trusted functions and for the packages that import this one.
	stateUses map[*types.Func]*stateUse
	// registered are the places that register code in the standard library, and
	// regDeps is the result of registeringDeps, or nil before it ran.
	registered []*registered
	regDeps    *[]*types.Package
	gets       *libraryGets // programGets
	// regImporters is the result of registeringImporters, or nil before it ran. seenBelow, if it
	// is not nil, is what eachVisible gives (registeredFor).
	regImporters *[]string
	// outsideUses has each function, and outsideCalls the calls after which the state is
	// unknown (outsidecode.go).
	outsideUses map[*types.Func]*outsideUse
	// ifaceAsserts is assertsToInterface, once it is computed.
	ifaceAsserts *bool
	outsideCalls map[*ast.CallExpr]bool
	// unseenCalls has the ones of outsideCalls that are a call of a function value that
	// go2lean does not see: the result is unknown too (findUnseenCalls).
	unseenCalls  map[*ast.CallExpr]bool
	callerValues map[types.Type]bool // the results of callerValue
	seenBelow    *[]*types.Var
	litsWrite    *bool // the result of captures, or nil before it ran
	// embedFields are the types of the embedded fields of the package (embeds).
	embedFields map[types.Object]bool
	// hooks is the result of hookMethods, or nil before it ran.
	hooks *[]hookMethod
	// memErrors is the result of ownMemError, or nil before it ran.
	memErrors *bool
	// madeErrors is the result of makesErrors, or nil before it ran.
	madeErrors *bool
	// callsOnly tells for each function which of its parameters it only calls
	// before it returns (onlyCalls).
	callsOnly map[*types.Func][]bool

	// deepOut gives, for each function of the package, the parameters
	// through whose own slices, maps or pointers the function can write.
	// See deepWrites.
	deepOut map[*types.Func]map[int]bool

	// growth gives, for each function of the package, what it does to the
	// length of the slices of its parameters. See findGrowth.
	growth map[*types.Func]*growth

	// resShares gives, for each function of the package and each of its
	// results, the parameters whose memory the result can share. See
	// findResShares.
	resShares map[*types.Func][]map[int]bool

	// sums gives the summary of each function of the package: the
	// parameters that it can keep after the call. See findSummaries.
	sums map[*types.Func]*funcSummary

	// appendRet gives, for each append function, the index of its slice
	// parameter (see appendret.go).
	appendRet map[*types.Func]int
	// appendWrites: the append functions that append to their parameter
	// before they return it (issue #121).
	appendWrites map[*types.Func]bool

	// inputs are the functions of the package that read an input and run
	// in GoIO (see inputs.go).
	inputs map[*types.Func]bool

	// heapFuncs are the functions of the package that run in HeapM (see
	// heap.go). heapValue is set while the translator makes the value of a
	// new node, where a value of a marked type is permitted.
	heapFuncs    map[*types.Func]bool
	packageViews map[string]packageView
	packageSlots map[packageSlot]string
	syncFuncs    map[*types.Func]ast.Node
	// heapEff is the effect of each function of the heap (the default
	// frame), and heapStores the marked types of the package, in the order
	// of the stores of Mem.
	heapEff    map[*types.Func]*heapEffect
	heapUses   map[*types.Func]map[nodeField]bool // heapUsesOf
	heapStores []*types.TypeName
	// nodeConversions are the marked types, also of other packages, to a pointer to which the
	// package converts a pointer to another type (heapconvert.go).
	nodeConversions map[*types.TypeName]bool
	// genericStores are the generic marked types, whose stores are in MemOf. genericHeap has
	// the functions that run in it, and heapInsts the instances that Mem has (heapgeneric.go).
	genericStores []*types.TypeName
	genericHeap   map[*types.Func]bool
	heapInsts     []heapInst
	// leanDefs are the functions with //lean:def: Lean definitions that a
	// contract can call (defs.go).
	leanDefs  map[*types.Func]*leanDef
	heapValue int

	// stateVars are the package-level variables that a function changes
	// (issue #134, pkgstate.go), with their fields of Mem; stateOrder has
	// them in the order of the source, and stateInit gives the initial
	// value of each field (initSection).
	stateVars map[types.Object]string
	// codeRuns gives the function values that each function runs (unseencode.go).
	codeRuns map[*types.Func]*codeRun
	// unseenNames has the functions that code with no translation names (unseenCallers).
	unseenNames map[types.Object]bool
	globalBusy  map[*types.Var]bool // globalCode
	stateOrder  []types.Object
	stateInit   map[types.Object]string
	// regexpVars are the variables that constRegexps gives.
	regexpVars map[types.Object]bool
	// stateRejected are the declarations of variables that change that
	// findStateVars rejected: pkgVars gives no second error.
	stateRejected map[*ast.ValueSpec]bool
	// netipParse records ParseAddr calls with an unobserved error payload.
	netipParse map[*ast.CallExpr]bool
}

const builtinsFile = "lean_contracts.go"

const contractBuiltins = `
func lean_length(p any) int           { return 0 }
func lean_forall(f any) bool          { return true }
func lean_exists(f any) bool          { return true }
func lean_implies(a, b bool) bool     { return true }
func lean_old[T any](x T) T           { return x }
func lean_perm[T any](a, b []T) bool  { return true }
func lean_has[K comparable, V any](m map[K]V, k K) bool { return true }
func lean_iterations() int { return 0 }
func lean_entry[T any](x T) T { return x }
func lean_decimal(s string) int { return 0 }
func lean_returns(call any) bool { return true }
func lean_panicking() bool { return false }
func lean_ended() bool { return false }
`

// stdModel is the Lean model of a Go standard library function (see
// lean/Go2Lean/Std.lean, lean/Go2Lean/Strings.lean,
// lean/Go2Lean/StringsMore.lean and lean/Go2Lean/Bytes.lean).
type stdModel struct {
	lean   string // the Lean function
	inout  []int  // the slice arguments that it writes
	noKeep bool   // the call does not retain any argument

	// contract is the Lean function that a contract uses for a call, with
	// string or []byte arguments and one result. Empty: contracts cannot
	// call it.
	contract string

	// variadic: the Lean function takes the arguments of the ... parameter
	// as one slice.
	variadic bool

	// appendArg: the result can share memory with argument 0, as the result
	// of append. The caller must write v = F(v, …) (see appendret.go).
	appendArg bool

	// alias: in Go the result shares memory with a slice argument (a
	// subslice, such as the result of bytes.TrimSpace). The model gives a
	// copy, so the rules of a slice expression apply (see checkAliasing).
	alias bool
	// The translation of a package in std/ (see lib.go).
	lib       string // its Lean module
	appendRet bool   // an append function on its first parameter (see appendret.go)

	// lessSlice: sort.Slice and sort.SliceStable. The call takes a slice
	// and a less function that reads the slice (see lessLit).
	lessSlice bool
	// sortIface: sort.Sort, sort.Stable and sort.IsSorted. The call takes
	// T(x) for a slice variable x and a sort type T, sort.IntSlice(x),
	// sort.StringSlice(x) or sort.Reverse of one of these (see sorttype.go).
	sortIface bool
	// seq: slices.Collect and slices.Sorted. The argument must be a call of
	// one of the functions of the map, which gives the model, and the model
	// takes the argument of that call (see seqCall).
	seq map[string]string
}

// stdModels are the standard library functions that have a Lean model.
var stdModels = map[string]stdModel{
	"runtime.Callers":                  {lean: "Std.runtimeCallers", inout: []int{1}, noKeep: true},
	"sort.Ints":                        {lean: "Std.sortInts", inout: []int{0}},
	"unicode/utf16.DecodeRune":         {lean: "Std.utf16DecodeRune"},
	"math/big.NewInt":                  {lean: "Std.bigNewInt"},
	"math/big.Int.Set":                 {lean: "Std.bigIntSet", inout: []int{0}},
	"math/big.Int.SetInt64":            {lean: "Std.bigIntSetInt64", inout: []int{0}},
	"math/big.Int.Abs":                 {lean: "Std.bigIntAbs", inout: []int{0}},
	"math/big.Int.Add":                 {lean: "Std.bigIntAdd", inout: []int{0}},
	"math/big.Int.Sub":                 {lean: "Std.bigIntSub", inout: []int{0}},
	"math/big.Int.Mul":                 {lean: "Std.bigIntMul", inout: []int{0}},
	"math/big.Int.Div":                 {lean: "Std.bigIntDiv", inout: []int{0}},
	"math/big.Int.DivMod":              {lean: "Std.bigIntDivMod", inout: []int{0, 3}},
	"math/big.Int.Sign":                {lean: "Std.bigIntSign"},
	"math/big.Int.Cmp":                 {lean: "Std.bigIntCmp"},
	"math/big.Int.IsInt64":             {lean: "Std.bigIntIsInt64"},
	"math/big.Int.Int64":               {lean: "Std.bigIntInt64"},
	"math/big.Int.String":              {lean: "Std.bigIntString"},
	"html.EscapeString":                {lean: "Std.htmlEscapeString"},
	"net/http.CanonicalHeaderKey":      {lean: "Std.httpCanonicalHeaderKey"},
	"net/http.NotFoundHandler":         {lean: "Std.httpNotFoundHandler"},
	"net/http.RedirectHandler":         {lean: "Std.httpRedirectHandler"},
	"strings.Split":                    {lean: "Std.stringsSplit", contract: "Strings.splitSlice"},
	"strings.SplitN":                   {lean: "Std.stringsSplitN"},
	"strings.HasPrefix":                {lean: "Std.stringsHasPrefix", contract: "Strings.hasPrefix"},
	"strings.Index":                    {lean: "Std.stringsIndex", contract: "Strings.indexGo"},
	"strings.IndexByte":                {lean: "Std.stringsIndexByte"},
	"strings.IndexRune":                {lean: "Std.stringsIndexRune"},
	"strings.ContainsRune":             {lean: "Std.stringsContainsRune"},
	"strings.IndexAny":                 {lean: "Std.stringsIndexAny"},
	"strings.ContainsAny":              {lean: "Std.stringsContainsAny"},
	"strings.LastIndexAny":             {lean: "Std.stringsLastIndexAny"},
	"strings.LastIndexByte":            {lean: "Std.stringsLastIndexByte"},
	"strings.Compare":                  {lean: "Std.stringsCompare"},
	"strings.Clone":                    {lean: "Std.stringsClone"},
	"strings.CutPrefix":                {lean: "Std.stringsCutPrefix"},
	"strings.CutSuffix":                {lean: "Std.stringsCutSuffix"},
	"bytes.IndexRune":                  {lean: "Std.bytesIndexRune"},
	"bytes.ContainsRune":               {lean: "Std.bytesContainsRune"},
	"bytes.IndexAny":                   {lean: "Std.bytesIndexAny"},
	"bytes.ContainsAny":                {lean: "Std.bytesContainsAny"},
	"bytes.LastIndexAny":               {lean: "Std.bytesLastIndexAny"},
	"bytes.LastIndexByte":              {lean: "Std.bytesLastIndexByte"},
	"strings.LastIndex":                {lean: "Std.stringsLastIndex", contract: "Strings.lastIndexGo"},
	"strings.Count":                    {lean: "Std.stringsCount", contract: "Strings.countGo"},
	"strings.Cut":                      {lean: "Std.stringsCut"},
	"strings.Contains":                 {lean: "Std.stringsContains", contract: "Strings.contains"},
	"strings.HasSuffix":                {lean: "Std.stringsHasSuffix", contract: "Strings.hasSuffix"},
	"strings.TrimPrefix":               {lean: "Std.stringsTrimPrefix", contract: "Strings.trimPrefix"},
	"strings.TrimSuffix":               {lean: "Std.stringsTrimSuffix", contract: "Strings.trimSuffix"},
	"strings.TrimSpace":                {lean: "Std.stringsTrimSpace", contract: "Strings.trimSpace"},
	"strings.Trim":                     {lean: "Std.stringsTrim", contract: "Strings.trim"},
	"strings.TrimLeft":                 {lean: "Std.stringsTrimLeft", contract: "Strings.trimLeft"},
	"strings.TrimRight":                {lean: "Std.stringsTrimRight", contract: "Strings.trimRight"},
	"strings.ToLower":                  {lean: "Std.stringsToLower", contract: "Strings.toLower"},
	"strings.ToUpper":                  {lean: "Std.stringsToUpper", contract: "Strings.toUpper"},
	"strings.EqualFold":                {lean: "Std.stringsEqualFold", contract: "Strings.equalFold"},
	"strings.Fields":                   {lean: "Std.stringsFields", contract: "Strings.fieldsSlice"},
	"strings.ToValidUTF8":              {lean: "Std.stringsToValidUTF8", contract: "Strings.toValidUTF8"},
	"strings.Join":                     {lean: "Std.stringsJoin"},
	"strings.Replace":                  {lean: "Std.stringsReplace"},
	"strings.ReplaceAll":               {lean: "Std.stringsReplaceAll", contract: "Strings.replaceAll"},
	"strings.Repeat":                   {lean: "Std.stringsRepeat"},
	"strings.NewReplacer":              {lean: "Std.stringsNewReplacer", variadic: true},
	"strconv.ParseUint":                {lean: "Std.strconvParseUint"},
	"strconv.ParseInt":                 {lean: "Std.strconvParseInt"},
	"strconv.ParseBool":                {lean: "Std.strconvParseBool"},
	"strconv.Atoi":                     {lean: "Std.strconvAtoi"},
	"strconv.Itoa":                     {lean: "Std.strconvItoa"},
	"strconv.FormatInt":                {lean: "Std.strconvFormatInt"},
	"strconv.FormatUint":               {lean: "Std.strconvFormatUint"},
	"strconv.FormatBool":               {lean: "Std.strconvFormatBool"},
	"strconv.AppendFloat":              {lean: "Std.strconvAppendFloat", appendArg: true},
	"strconv.AppendInt":                {lean: "Std.strconvAppendInt", appendArg: true},
	"strconv.AppendUint":               {lean: "Std.strconvAppendUint", appendArg: true},
	"strconv.AppendBool":               {lean: "Std.strconvAppendBool", appendArg: true},
	"strconv.Quote":                    {lean: "Std.strconvQuote", contract: "Strconv.quoteGo"},
	"strconv.QuoteToASCII":             {lean: "Std.strconvQuoteToASCII"},
	"strconv.QuoteToGraphic":           {lean: "Std.strconvQuoteToGraphic"},
	"strconv.QuoteRune":                {lean: "Std.strconvQuoteRune"},
	"strconv.QuoteRuneToASCII":         {lean: "Std.strconvQuoteRuneToASCII"},
	"strconv.QuoteRuneToGraphic":       {lean: "Std.strconvQuoteRuneToGraphic"},
	"strconv.AppendQuote":              {lean: "Std.strconvAppendQuote", appendArg: true},
	"strconv.AppendQuoteToASCII":       {lean: "Std.strconvAppendQuoteToASCII", appendArg: true},
	"strconv.AppendQuoteToGraphic":     {lean: "Std.strconvAppendQuoteToGraphic", appendArg: true},
	"strconv.AppendQuoteRune":          {lean: "Std.strconvAppendQuoteRune", appendArg: true},
	"strconv.AppendQuoteRuneToASCII":   {lean: "Std.strconvAppendQuoteRuneToASCII", appendArg: true},
	"strconv.AppendQuoteRuneToGraphic": {lean: "Std.strconvAppendQuoteRuneToGraphic", appendArg: true},
	"strconv.QuotedPrefix":             {lean: "Std.strconvQuotedPrefix"},
	"strconv.IsPrint":                  {lean: LibRoot + ".Unicode.IsPrint", lib: "Unicode"},
	"strconv.IsGraphic":                {lean: LibRoot + ".Unicode.IsGraphic", lib: "Unicode"},
	"strconv.Unquote":                  {lean: "Std.strconvUnquote"},
	"strconv.UnquoteChar":              {lean: "Std.strconvUnquoteChar"},
	"strconv.CanBackquote":             {lean: "Std.strconvCanBackquote"},
	"sort.StringSlice.Sort":            {lean: "Std.slicesSort", inout: []int{0}},
	"sort.Strings":                     {lean: "Std.slicesSort", inout: []int{0}},
	"slices.Sort":                      {lean: "Std.slicesSort", inout: []int{0}},
	"slices.Contains":                  {lean: "Std.slicesContains"},
	"slices.Index":                     {lean: "Std.slicesIndex"},
	"slices.Equal":                     {lean: "Std.slicesEqual"},
	"slices.Clone":                     {lean: "Std.slicesClone"},
	"slices.Reverse":                   {lean: "Std.slicesReverse", inout: []int{0}},
	"slices.Insert":                    {lean: "Std.slicesInsert", variadic: true, appendArg: true},
	"slices.Delete":                    {lean: "Std.slicesDelete", appendArg: true},
	"slices.Compact":                   {lean: "Std.slicesCompact", appendArg: true},
	"slices.Max":                       {lean: "Std.slicesMax"},
	"slices.Min":                       {lean: "Std.slicesMin"},
	"slices.IsSorted":                  {lean: "Std.slicesIsSorted"},
	"slices.BinarySearch":              {lean: "Std.slicesBinarySearch"},
	"slices.Compare":                   {lean: "Std.slicesCompare"},
	"slices.Concat":                    {lean: "Std.slicesConcat", variadic: true},
	"slices.Repeat":                    {lean: "Std.slicesRepeat"},
	"sort.IntsAreSorted":               {lean: "Std.slicesIsSorted"},
	"sort.StringsAreSorted":            {lean: "Std.slicesIsSorted"},
	"sort.SearchInts":                  {lean: "Std.sortSearchOrd"},
	"sort.SearchStrings":               {lean: "Std.sortSearchOrd"},
	"maps.Clone":                       {lean: "Std.mapsClone"},
	"maps.Copy":                        {lean: "Std.mapsCopy", inout: []int{0}},
	"maps.Equal":                       {lean: "Std.mapsEqual"},
	"maps.EqualFunc":                   {lean: "Std.mapsEqualFunc"},
	"maps.DeleteFunc":                  {lean: "Std.mapsDeleteFunc", inout: []int{0}},
	"cmp.Compare":                      {lean: "Std.cmpCompare"},
	"sort.Slice":                       {lean: "Std.sortSlice", inout: []int{0}, lessSlice: true},
	"sort.SliceStable":                 {lean: "Std.sortSliceStable", inout: []int{0}, lessSlice: true},
	"sort.Sort":                        {lean: "Std.sortSlice", inout: []int{0}, sortIface: true},
	"sort.Stable":                      {lean: "Std.sortSliceStable", inout: []int{0}, sortIface: true},
	"sort.IsSorted":                    {lean: "Std.sortSliceIsSorted", sortIface: true},
	"slices.Collect": {lean: "slices.Collect", seq: map[string]string{
		"maps.Keys": "Std.mapsKeysCollect", "maps.Values": "Std.mapsValuesCollect", "slices.Values": "Std.slicesClone"}},
	"slices.Sorted": {lean: "slices.Sorted", seq: map[string]string{
		"maps.Keys": "Std.mapsKeysSorted", "maps.Values": "Std.mapsValuesSorted", "slices.Values": "Std.slicesSort"}},
	"slices.SortedFunc": {lean: "slices.SortedFunc", seq: map[string]string{
		"maps.Keys": "Std.mapsKeysSortedFunc", "maps.Values": "Std.mapsValuesSortedFunc", "slices.Values": "Std.slicesSortFunc"}},
	"slices.SortedStableFunc": {lean: "slices.SortedStableFunc", seq: map[string]string{
		"maps.Keys": "Std.mapsKeysSortedFunc", "maps.Values": "Std.mapsValuesSortedFunc", "slices.Values": "Std.slicesSortStableFunc"}},
	"slices.SortFunc":         {lean: "Std.slicesSortFunc", inout: []int{0}},
	"slices.SortStableFunc":   {lean: "Std.slicesSortStableFunc", inout: []int{0}},
	"sort.Search":             {lean: "Std.sortSearch"},
	"slices.IndexFunc":        {lean: "Std.slicesIndexFunc"},
	"slices.ContainsFunc":     {lean: "Std.slicesContainsFunc"},
	"slices.DeleteFunc":       {lean: "Std.slicesDeleteFunc", appendArg: true},
	"slices.MaxFunc":          {lean: "Std.slicesMaxFunc"},
	"slices.MinFunc":          {lean: "Std.slicesMinFunc"},
	"slices.IsSortedFunc":     {lean: "Std.slicesIsSortedFunc"},
	"slices.EqualFunc":        {lean: "Std.slicesEqualFunc"},
	"slices.CompareFunc":      {lean: "Std.slicesCompareFunc"},
	"slices.CompactFunc":      {lean: "Std.slicesCompactFunc", appendArg: true},
	"slices.BinarySearchFunc": {lean: "Std.slicesBinarySearchFunc"},
	"sort.SliceIsSorted":      {lean: "Std.sortSliceIsSorted", lessSlice: true},
	"sort.Find":               {lean: "Std.sortFind"},
	"slices.Replace":          {lean: "Std.slicesReplace", variadic: true, appendArg: true},
	"slices.Clip":             {lean: "Std.slicesClip", alias: true},
	"slices.Grow":             {lean: "Std.slicesGrow", appendArg: true},
	"cmp.Less":                {lean: "Std.cmpLess"},
	"cmp.Or":                  {lean: "Std.cmpOr", variadic: true},
	"strings.IndexFunc":       {lean: "Std.stringsIndexFunc"},
	"strings.LastIndexFunc":   {lean: "Std.stringsLastIndexFunc"},
	"strings.TrimLeftFunc":    {lean: "Std.stringsTrimLeftFunc"},
	"strings.TrimRightFunc":   {lean: "Std.stringsTrimRightFunc"},
	"strings.TrimFunc":        {lean: "Std.stringsTrimFunc"},
	"strings.Map":             {lean: "Std.stringsMap"},
	"strings.FieldsFunc":      {lean: "Std.stringsFieldsFunc"},

	"bytes.Equal":           {lean: "Std.bytesEqual", contract: "Bytes.equal"},
	"bytes.Compare":         {lean: "Std.bytesCompare", contract: "Bytes.compare"},
	"bytes.HasPrefix":       {lean: "Std.bytesHasPrefix", contract: "Bytes.hasPrefix"},
	"bytes.HasSuffix":       {lean: "Std.bytesHasSuffix", contract: "Bytes.hasSuffix"},
	"bytes.Contains":        {lean: "Std.bytesContains", contract: "Bytes.contains"},
	"bytes.Index":           {lean: "Std.bytesIndex", contract: "Bytes.index"},
	"bytes.LastIndex":       {lean: "Std.bytesLastIndex", contract: "Bytes.lastIndex"},
	"bytes.IndexByte":       {lean: "Std.bytesIndexByte"},
	"bytes.Count":           {lean: "Std.bytesCount", contract: "Bytes.count"},
	"bytes.EqualFold":       {lean: "Std.bytesEqualFold", contract: "Bytes.equalFold"},
	"bytes.TrimSpace":       {lean: "Std.bytesTrimSpace", contract: "Bytes.trimSpace", alias: true},
	"bytes.TrimPrefix":      {lean: "Std.bytesTrimPrefix", contract: "Bytes.trimPrefix", alias: true},
	"bytes.TrimSuffix":      {lean: "Std.bytesTrimSuffix", contract: "Bytes.trimSuffix", alias: true},
	"bytes.Trim":            {lean: "Std.bytesTrim", contract: "Bytes.trim", alias: true},
	"bytes.TrimLeft":        {lean: "Std.bytesTrimLeft", contract: "Bytes.trimLeft", alias: true},
	"bytes.TrimRight":       {lean: "Std.bytesTrimRight", contract: "Bytes.trimRight", alias: true},
	"bytes.Split":           {lean: "Std.bytesSplit", contract: "Bytes.splitSlice", alias: true},
	"bytes.Fields":          {lean: "Std.bytesFields", contract: "Bytes.fieldsSlice", alias: true},
	"bufio.ScanBytes":       {lean: "Std.bufioScanBytes", alias: true},
	"bufio.ScanLines":       {lean: "Std.bufioScanLines", alias: true},
	"bufio.ScanRunes":       {lean: "Std.bufioScanRunes", alias: true},
	"bufio.ScanWords":       {lean: "Std.bufioScanWords", alias: true},
	"bytes.Cut":             {lean: "Std.bytesCut", alias: true},
	"bytes.SplitAfter":      {lean: "Std.bytesSplitAfter", alias: true},
	"bytes.SplitAfterN":     {lean: "Std.bytesSplitAfterN", alias: true},
	"bytes.Clone":           {lean: "Std.bytesClone"},
	"strings.SplitAfter":    {lean: "Std.stringsSplitAfter"},
	"strings.SplitAfterN":   {lean: "Std.stringsSplitAfterN"},
	"bytes.CutPrefix":       {lean: "Std.bytesCutPrefix", alias: true},
	"bytes.CutSuffix":       {lean: "Std.bytesCutSuffix", alias: true},
	"bytes.SplitN":          {lean: "Std.bytesSplitN", alias: true},
	"bytes.TrimFunc":        {lean: "Std.bytesTrimFunc", alias: true},
	"bytes.TrimLeftFunc":    {lean: "Std.bytesTrimLeftFunc", alias: true},
	"bytes.TrimRightFunc":   {lean: "Std.bytesTrimRightFunc", alias: true},
	"bytes.FieldsFunc":      {lean: "Std.bytesFieldsFunc", alias: true},
	"bytes.Replace":         {lean: "Std.bytesReplace"},
	"bytes.ReplaceAll":      {lean: "Std.bytesReplaceAll"},
	"bytes.ToValidUTF8":     {lean: "Std.bytesToValidUTF8"},
	"bytes.Runes":           {lean: "Std.bytesRunes"},
	"bytes.Map":             {lean: "Std.bytesMap"},
	"bytes.IndexFunc":       {lean: "Std.bytesIndexFunc"},
	"bytes.LastIndexFunc":   {lean: "Std.bytesLastIndexFunc"},
	"bytes.ContainsFunc":    {lean: "Std.bytesContainsFunc"},
	"strings.ContainsFunc":  {lean: "Std.stringsContainsFunc"},
	"bytes.Join":            {lean: "Std.bytesJoin"},
	"bytes.Repeat":          {lean: "Std.bytesRepeat"},
	"bytes.ToLower":         {lean: "Std.bytesToLower", contract: "Bytes.toLower"},
	"bytes.ToUpper":         {lean: "Std.bytesToUpper", contract: "Bytes.toUpper"},
	"bytes.NewBufferString": {lean: "Std.bytesNewBufferString"},
	"bytes.NewBuffer":       {lean: "Std.bytesNewBuffer"},
	"bytes.NewReader":       {lean: "Std.bytesNewReader"},
	"strings.NewReader":     {lean: "Std.stringsNewReader"},
	"math.Abs":              {lean: "Std.mathAbs"},
	"math.Floor":            {lean: "Std.mathFloor"},
	"math.Ceil":             {lean: "Std.mathCeil"},
	"math.Sqrt":             {lean: "Std.mathSqrt"},
	"math.IsNaN":            {lean: "Std.mathIsNaN"},
	"math.IsInf":            {lean: "Std.mathIsInf"},
	"math.Inf":              {lean: "Std.mathInf"},
	"math.NaN":              {lean: "Std.mathNaN"},
	"math.Trunc":            {lean: "Std.mathTrunc"},
	"math.Round":            {lean: "Std.mathRound"},
	"math.Mod":              {lean: "Std.mathMod"},
	"math.Max":              {lean: "Std.mathMax"},
	"math.Min":              {lean: "Std.mathMin"},
	"math.Float64bits":      {lean: "Std.mathFloat64bitsIO"},
	"math.Float64frombits":  {lean: "Std.mathFloat64frombits"},
	"math.Float32bits":      {lean: "Std.mathFloat32bitsIO"},
	"math.Float32frombits":  {lean: "Std.mathFloat32frombits"},
	"math.Pow":              {lean: "Std.mathPow"},
	"math.Exp":              {lean: "Std.mathExp"},
	"math.Log":              {lean: "Std.mathLog"},
	"math.Log2":             {lean: "Std.mathLog2"},
	"math.Sin":              {lean: "Std.mathSin"},
	"math.Cos":              {lean: "Std.mathCos"},
	"math.Cbrt":             {lean: "Std.mathCbrt"},
	"math.Hypot":            {lean: "Std.mathHypot"},
	"math.Log10":            {lean: "Std.mathLog10"},
	"math.Tan":              {lean: "Std.mathTan"},
	"math.Asin":             {lean: "Std.mathAsin"},
	"math.Acos":             {lean: "Std.mathAcos"},
	"math.Atan":             {lean: "Std.mathAtan"},
	"math.Atan2":            {lean: "Std.mathAtan2"},
	"math.Sinh":             {lean: "Std.mathSinh"},
	"math.Cosh":             {lean: "Std.mathCosh"},
	"math.Tanh":             {lean: "Std.mathTanh"},
	"math.Exp2":             {lean: "Std.mathExp2"},
	"math.Expm1":            {lean: "Std.mathExpm1"},
	"math.Log1p":            {lean: "Std.mathLog1p"},
	"math.Signbit":          {lean: "Std.mathSignbitIO"},
	"math.Copysign":         {lean: "Std.mathCopysignIO"},
	"math.Frexp":            {lean: "Std.mathFrexp"},
	"math.Ldexp":            {lean: "Std.mathLdexp"},
	"math.Modf":             {lean: "Std.mathModf"},
	"math.Nextafter":        {lean: "Std.mathNextafter"},
	"math.Dim":              {lean: "Std.mathDim"},
	"math.Remainder":        {lean: "Std.mathRemainder"},
	"math.FMA":              {lean: "Std.mathFMA"},
	"math.Pow10":            {lean: "Std.mathPow10"},
	"math.RoundToEven":      {lean: "Std.mathRoundToEven"},
	"math.Nextafter32":      {lean: "Std.mathNextafter32"},
	"math.Asinh":            {lean: "Std.mathAsinh"},
	"math.Acosh":            {lean: "Std.mathAcosh"},
	"math.Atanh":            {lean: "Std.mathAtanh"},
	"math.Sincos":           {lean: "Std.mathSincos"},
	"math.Lgamma":           {lean: "Std.mathLgamma"},
	"math.Erfinv":           {lean: "Std.mathErfinv"},
	"math.Erfcinv":          {lean: "Std.mathErfcinv"},
	"math.J0":               {lean: "Std.mathJ0"},
	"math.J1":               {lean: "Std.mathJ1"},
	"math.Jn":               {lean: "Std.mathJn"},
	"math.Y0":               {lean: "Std.mathY0"},
	"math.Y1":               {lean: "Std.mathY1"},
	"math.Yn":               {lean: "Std.mathYn"},
	"math.Logb":             {lean: "Std.mathLogb"},
	"math.Ilogb":            {lean: "Std.mathIlogb"},
	"math.Erf":              {lean: "Std.mathErf"},
	"math.Erfc":             {lean: "Std.mathErfc"},
	"math.Gamma":            {lean: "Std.mathGamma"},
	"strconv.FormatFloat":   {lean: "Std.strconvFormatFloat"},
	"strconv.ParseFloat":    {lean: "Std.strconvParseFloat"},
	"path.Clean":            {lean: "Std.pathClean", contract: "Path.clean"},
	"path.Join":             {lean: "Std.pathJoin", variadic: true},
	"path.Split":            {lean: "Std.pathSplit"},
	"path.Base":             {lean: "Std.pathBase", contract: "Path.base"},
	"path.Dir":              {lean: "Std.pathDir", contract: "Path.dir"},
	"path.Ext":              {lean: "Std.pathExt", contract: "Path.ext"},
	"path.IsAbs":            {lean: "Std.pathIsAbs", contract: "Path.isAbs"},
	// The receiver and source restrictions are checked in checkBase64.
	"encoding/base64.Encoding.DecodeString":   {lean: "Std.base64DecodeString", noKeep: true},
	"encoding/base64.Encoding.Encode":         {lean: "Std.base64Encode", inout: []int{1}, noKeep: true},
	"encoding/base64.Encoding.EncodeToString": {lean: "Std.base64EncodeToString", noKeep: true},
	"encoding/base64.Encoding.EncodedLen":     {lean: "Std.base64EncodedLen", noKeep: true},
	// The methods of binary.BigEndian and binary.LittleEndian: the receiver
	// has no fields, and the model does not take it. The receiver is
	// argument 0 of inout.
	"encoding/binary.bigEndian.Uint16":          {lean: "Std.binaryBigUint16", noKeep: true},
	"encoding/binary.bigEndian.PutUint16":       {lean: "Std.binaryBigPutUint16", inout: []int{1}, noKeep: true},
	"encoding/binary.bigEndian.AppendUint16":    {lean: "Std.binaryBigAppendUint16", appendArg: true},
	"encoding/binary.bigEndian.Uint32":          {lean: "Std.binaryBigUint32", noKeep: true},
	"encoding/binary.bigEndian.PutUint32":       {lean: "Std.binaryBigPutUint32", inout: []int{1}, noKeep: true},
	"encoding/binary.bigEndian.AppendUint32":    {lean: "Std.binaryBigAppendUint32", appendArg: true},
	"encoding/binary.bigEndian.Uint64":          {lean: "Std.binaryBigUint64", noKeep: true},
	"encoding/binary.bigEndian.PutUint64":       {lean: "Std.binaryBigPutUint64", inout: []int{1}, noKeep: true},
	"encoding/binary.bigEndian.AppendUint64":    {lean: "Std.binaryBigAppendUint64", appendArg: true},
	"encoding/binary.littleEndian.Uint16":       {lean: "Std.binaryLittleUint16", noKeep: true},
	"encoding/binary.littleEndian.PutUint16":    {lean: "Std.binaryLittlePutUint16", inout: []int{1}, noKeep: true},
	"encoding/binary.littleEndian.AppendUint16": {lean: "Std.binaryLittleAppendUint16", appendArg: true},
	"encoding/binary.littleEndian.Uint32":       {lean: "Std.binaryLittleUint32", noKeep: true},
	"encoding/binary.littleEndian.PutUint32":    {lean: "Std.binaryLittlePutUint32", inout: []int{1}, noKeep: true},
	"encoding/binary.littleEndian.AppendUint32": {lean: "Std.binaryLittleAppendUint32", appendArg: true},
	"encoding/binary.littleEndian.Uint64":       {lean: "Std.binaryLittleUint64", noKeep: true},
	"encoding/binary.littleEndian.PutUint64":    {lean: "Std.binaryLittlePutUint64", inout: []int{1}, noKeep: true},
	"encoding/binary.littleEndian.AppendUint64": {lean: "Std.binaryLittleAppendUint64", appendArg: true},
	"encoding/hex.EncodeToString":               {lean: "Std.hexEncodeToString"},
	"encoding/hex.DecodeString":                 {lean: "Std.hexDecodeString"},
	"encoding/hex.EncodedLen":                   {lean: "Std.hexEncodedLen"},
	"encoding/hex.DecodedLen":                   {lean: "Std.hexDecodedLen"},
	"encoding/hex.Encode":                       {lean: "Std.hexEncode", inout: []int{0}, noKeep: true},
	"encoding/hex.Decode":                       {lean: "Std.hexDecode", inout: []int{0}},
	// path/filepath where the separator is / (the platforms of go2lean):
	// the path functions, and ToSlash and FromSlash give the path.
	"path/filepath.Clean":     {lean: "Std.pathClean", contract: "Path.clean"},
	"path/filepath.Join":      {lean: "Std.filepathJoin", variadic: true},
	"path/filepath.Match":     {lean: "Std.filepathMatch"},
	"path/filepath.Split":     {lean: "Std.pathSplit"},
	"path/filepath.Base":      {lean: "Std.pathBase", contract: "Path.base"},
	"path/filepath.Dir":       {lean: "Std.pathDir", contract: "Path.dir"},
	"path/filepath.Ext":       {lean: "Std.pathExt", contract: "Path.ext"},
	"path/filepath.IsAbs":     {lean: "Std.pathIsAbs", contract: "Path.isAbs"},
	"path/filepath.ToSlash":   {lean: "Std.filepathSlash"},
	"path/filepath.FromSlash": {lean: "Std.filepathSlash"},
}

func (t *translator) stdModel(fn *types.Func) (stdModel, bool) {
	if fn.Pkg() == nil || fn.Pkg() == t.pkg {
		return stdModel{}, false
	}
	if recv := fn.Type().(*types.Signature).Recv(); recv != nil {
		// Methods only match models registered for their receiver type.
		path, name, _ := sysNamed(recv.Type())
		if name == "" {
			return stdModel{}, false
		}
		m, ok := stdModels[path+"."+name+"."+fn.Name()]
		return m, ok
	}
	if m, ok := stdModels[fn.Pkg().Path()+"."+fn.Name()]; ok {
		return m, true
	}
	return libModel(fn)
}

// inoutOf gives the slice and pointer parameters that a function writes.
func (t *translator) inoutOf(fn *types.Func) []int {
	if m, ok := t.stdModel(fn); ok {
		return m.inout
	}
	if t.isDep(fn.Pkg()) {
		return t.depInOut(fn)
	}
	// The method of an instance of a generic type is another object than its
	// declaration (issue #955).
	return t.inout[fn.Origin()]
}

// packedParam gives the index of the ... parameter of callee, counting the
// receiver as 0, if the call passes it separate arguments: then Go puts
// them in a new slice, and no variable of the caller sees what the callee
// writes in it. Else it gives -1.
func packedParam(call *ast.CallExpr, callee *types.Func) int {
	sig := callee.Type().(*types.Signature)
	if !sig.Variadic() || call.Ellipsis.IsValid() {
		return -1
	}
	return len(allParams(sig)) - 1
}

// isDep tells if a package is another package of the program, which
// go2lean translates too: a package of the module (go list gives its
// module), or, with no module, a package that is not of the standard
// library (isStdPath). A package of another module is not: go2lean does not translate
// it (otherModule).
func (t *translator) isDep(p *types.Package) bool {
	if p == nil || p == t.pkg || t.otherModule(p) {
		return false
	}
	if t.opts.modules[p.Path()] != "" {
		return true
	}
	return !isStdPath(p.Path())
}

// names gives the Lean names of the package.
func (t *translator) names() Names {
	if t.opts.Lib {
		return libNames(t.pkg.Name())
	}
	return PackageNames(relPath(t.opts.PkgPath, t.opts.ModulePath), t.pkg.Name())
}

// depNames gives the Lean names of another package of the program: by its
// path from the root of its own module.
func (t *translator) depNames(p *types.Package) Names {
	return PackageNames(relPath(p.Path(), t.opts.modules[p.Path()]), p.Name())
}

// depModule gives the Lean namespace of another package of the program, from
// the root: a parameter or a local with the name of the namespace (`q` of
// package q) would else hide it, and `q.G` would be the method G of the
// value (issue #265).
func (t *translator) depModule(p *types.Package) string {
	return "_root_." + t.depNames(p).Namespace
}

// depInOut gives the in-out parameters of a function of another package.
// It only analyses that package, as findInOut does, and does not translate
// it: a large dependency would take minutes.
func (t *translator) depInOut(fn *types.Func) []int {
	path := fn.Pkg().Path()
	funcs, ok := t.opts.depFuncs[path]
	if !ok {
		funcs = map[string][]int{}
		deep := map[string]map[int]bool{}
		// Set first, so that a cycle that go list would reject cannot loop.
		t.opts.depFuncs[path] = funcs
		t.opts.depDeep[path] = deep
		grow := map[string]*growth{}
		t.opts.depGrow[path] = grow
		res := map[string][]map[int]bool{}
		t.opts.depRes[path] = res
		sums := map[string]*funcSummary{}
		t.opts.depSum[path] = sums
		ins := map[string]bool{}
		t.opts.depInputs[path] = ins
		if srcs, err := t.opts.readPackage(path); err == nil {
			opts := Options{looks: t.opts.looks, shared: t.opts.shared, exports: t.opts.exports, modules: t.opts.modules, goPackages: t.opts.goPackages, settings: t.opts.settings, depFuncs: t.opts.depFuncs, depDeep: t.opts.depDeep, depGrow: t.opts.depGrow, depRes: t.opts.depRes, depSum: t.opts.depSum, depPairs: t.opts.depPairs, depInputs: t.opts.depInputs, depFacts: t.opts.depFacts, nodeText: t.opts.nodeText}
			if dt, err := check(srcs, opts); err == nil {
				dt.findInOut(dt.funcDecls())
				for fn, idx := range dt.inout {
					funcs[funcKey(fn)] = idx
				}
				dt.findGrowth()
				for fn, g := range dt.growth {
					grow[funcKey(fn)] = g
				}
				dt.findDeepOut()
				for fn, out := range dt.deepOut {
					deep[funcKey(fn)] = out
				}
				dt.findResShares()
				for fn, rs := range dt.resShares {
					res[funcKey(fn)] = rs
				}
				dt.shareSums = dt.newShareSums()
				t.opts.depPairs[path] = dt.shareSums
				dt.findSummaries()
				dt.findParamUses()
				dt.findWriters()
				dt.findStateful()
				for fn, sum := range dt.sums {
					sum.uses, sum.writer, sum.stateful = dt.paramUses[fn], dt.writers[fn], dt.stateful[fn]
					sums[funcKey(fn)] = sum
				}
				dt.findInputs(dt.funcDecls(), nil)
				for fn := range dt.inputs {
					ins[funcKey(fn)] = true
				}
				// depPairs keeps dt.
				dt.held, dt.fmtMethodsOf, dt.allUses = nil, nil, nil
			}
		}
	}
	return funcs[funcKey(fn)]
}

// funcDecls gives the functions of the package that the translator can
// translate, in the order of the files.
func (t *translator) funcDecls() []*ast.FuncDecl {
	var funcs []*ast.FuncDecl
	for _, f := range t.files {
		if t.fset.Position(f.Pos()).Filename == builtinsFile {
			continue
		}
		for _, d := range f.Decls {
			d, ok := d.(*ast.FuncDecl)
			if !ok || d.Body == nil || d.Recv == nil && d.Name.Name == "init" || d.Name.Name == "_" {
				continue
			}
			if d.Recv != nil && !t.valueReceiver(d) {
				continue
			}
			funcs = append(funcs, d)
		}
	}
	return funcs
}

func (t *translator) useDep(p *types.Package) {
	if t.deps == nil {
		t.deps = map[string]*types.Package{}
	}
	t.deps[p.Path()] = p
}

// valueReceiver tells if a method has a receiver of a struct type of the
// package, or a pointer to one.
func (t *translator) valueReceiver(d *ast.FuncDecl) bool {
	sig := t.info.Defs[d.Name].Type().(*types.Signature)
	rt := sig.Recv().Type()
	if p, ok := rt.(*types.Pointer); ok {
		rt = p.Elem()
	}
	named, ok := rt.(*types.Named)
	if !ok || named.Obj().Pkg() != t.pkg {
		return false
	}
	if _, ok = named.Underlying().(*types.Struct); ok {
		return true
	}
	return plainNamed(named)
}

// plainNamed tells if a type is a named type that is not a struct and not
// an interface, and that go2lean translates: a type whose underlying type is a
// basic type, a slice, an array, a map or a function (`type ID string`, `type
// Kind int`, `type IDs []string`, `type M map[string]int`), or a generic one
// that genericNamed permits. In Lean it is an abbreviation of the type that it
// names.
func plainNamed(ty types.Type) bool {
	named, ok := ty.(*types.Named)
	if !ok {
		return false
	}
	if named.TypeParams().Len() > 0 {
		return genericNamed(named)
	}
	switch u := named.Underlying().(type) {
	case *types.Basic:
		return u.Info()&types.IsUntyped == 0
	case *types.Slice, *types.Array, *types.Map, *types.Signature:
		return true
	}
	return false
}

// genericNamed tells if go2lean translates the generic type named, or an
// instance of one, that is not a struct: `type Mapper[K comparable, V any]
// map[K]V`. Its Lean abbreviation has the type parameters. Lean unfolds the
// abbreviation, so it finds the type arguments of a call of a method only if
// each of them is a part of the underlying type. A type with an array is not
// permitted, as its zero value has elements (see checkTypeArg), and one with a
// basic type cannot have its parameters in the underlying type.
func genericNamed(named *types.Named, seen ...*types.Named) bool {
	named = named.Origin()
	if named.TypeParams().Len() == 0 || slices.Contains(seen, named) {
		return false
	}
	seen = append(slices.Clone(seen), named)
	u := named.Underlying()
	switch u.(type) {
	case *types.Slice, *types.Map, *types.Signature:
	default:
		return false
	}
	for i := range named.TypeParams().Len() {
		tp := named.TypeParams().At(i)
		if unionTerms(tp) != nil || !fixesParam(u, tp, seen) {
			return false
		}
	}
	return true
}

// fixesParam tells if the type ty decides the type tp in it, when Lean
// compares the types: tp is in ty, and not only as an argument that an
// abbreviation does not use. seen has the generic types that the test is in, as
// a type can contain itself (leanType refuses it).
func fixesParam(ty types.Type, tp *types.TypeParam, seen []*types.Named) bool {
	switch u := types.Unalias(ty).(type) {
	case *types.TypeParam:
		return u == tp
	case *types.Slice:
		return fixesParam(u.Elem(), tp, seen)
	case *types.Array:
		return fixesParam(u.Elem(), tp, seen)
	case *types.Pointer:
		return fixesParam(u.Elem(), tp, seen)
	case *types.Map:
		return fixesParam(u.Key(), tp, seen) || fixesParam(u.Elem(), tp, seen)
	case *types.Signature:
		return fixesParam(u.Params(), tp, seen) || fixesParam(u.Results(), tp, seen)
	case *types.Tuple:
		for i := range u.Len() {
			if fixesParam(u.At(i).Type(), tp, seen) {
				return true
			}
		}
	case *types.Named:
		if _, ok := u.Underlying().(*types.Struct); !ok && !genericNamed(u, seen...) {
			return false
		}
		for i := range u.TypeArgs().Len() {
			if fixesParam(u.TypeArgs().At(i), tp, seen) {
				return true
			}
		}
	}
	return false
}

// funcObj gives the types.Func of a function declaration.
func (t *translator) funcObj(fd *ast.FuncDecl) *types.Func {
	return t.info.Defs[fd.Name].(*types.Func)
}

// unnamedRecv tells if fn is a method of a type that has no name, such as
// the method Error of the interface of the universe type error, or a method
// that an interface literal embeds. The translator has no Lean name for it.
func unnamedRecv(fn *types.Func) bool {
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Recv() == nil {
		return false
	}
	rt := sig.Recv().Type()
	if p, ok := rt.(*types.Pointer); ok {
		rt = p.Elem()
	}
	_, named := rt.(*types.Named)
	return !named
}

// methodName gives the Lean name of a method. The type `ID` of `type ID
// string` is an abbreviation, so Lean reads `x.get` for `x : IDs` as the
// method `IDs.get` before `Slice.get`; the translation uses these names of
// the library for the values of the type. So the name of a method of such a
// type that starts with a lower case letter has a prime.
//
// A method with the name of a type of its package (`func (l *List) Iter()
// Iter`) has a prime too. In the body of `def List.Iter`, Lean reads `Iter`
// as the function itself, and in the other methods of `List` as `List.Iter`,
// not as the type.
//
// A method with a name that Lean or go2lean makes in the namespace of the
// type (madeName: `isNil` of an interface, `chainLength`, `mk`) has a prime
// too: else Lean has two definitions of one name (issue #107).
func (t *translator) methodName(named *types.Named, name string) string {
	if plainNamed(named) && name != "" && name[0] >= 'a' && name[0] <= 'z' {
		return leanName(name + "'")
	}
	if madeName(named.Origin(), name) {
		return leanName(name + "'")
	}
	if p := named.Obj().Pkg(); p != nil {
		if _, ok := p.Scope().Lookup(name).(*types.TypeName); ok {
			return leanName(name + "'")
		}
	}
	return leanName(name)
}

// funcLeanName gives a name outside a direct call. Only a direct call
// can provide the view needed by an imported heap function.
func (t *translator) funcLeanName(fn *types.Func) string {
	if t.depHeap(fn) != nil {
		at := t.cur
		if at == nil {
			at = t.files[0]
		}
		return t.unsupportedIn(at, "a cross-package heap function used outside a direct call", issuePackageHeap)
	}
	return t.callableLeanName(fn)
}

// callableLeanName gives the Lean name of a function or method: F or T.M.
func (t *translator) callableLeanName(fn *types.Func) string {
	sig := fn.Type().(*types.Signature)
	if m, ok := t.stdModel(fn); ok {
		if m.lib != "" {
			t.useLib(m.lib)
		}
		return m.lean
	}
	if t.isDep(fn.Pkg()) {
		if t.depLeftOut(nil, fn) {
			return "sorry"
		}
		t.useDep(fn.Pkg())
		prefix := t.depModule(fn.Pkg()) + "."
		if sig.Recv() != nil {
			rt := sig.Recv().Type()
			if p, ok := rt.(*types.Pointer); ok {
				rt = p.Elem()
			}
			return prefix + leanName(rt.(*types.Named).Obj().Name()) + "." + t.methodName(rt.(*types.Named), fn.Name())
		}
		return prefix + leanName(fn.Name())
	}
	if sig.Recv() != nil {
		rt := sig.Recv().Type()
		if p, ok := rt.(*types.Pointer); ok {
			rt = p.Elem()
		}
		named := rt.(*types.Named)
		return leanName(named.Obj().Name()) + "." + t.methodName(named, fn.Name())
	}
	return t.qualified(fn.Name())
}

// qualified gives the Lean name of a function, a type or a variable of the
// package. In `def T.m` and in `structure T`, Lean opens the namespace T, so
// it reads `f` as the field or the method `T.f` of T (in `def T.f`, as the
// function itself), not as the name of the package. Then the name is the
// full name, from the root: a parameter or a local with the name of the
// namespace would else hide it (issue #265).
func (t *translator) qualified(name string) string {
	if t.ns != nil && t.hasMember(t.ns, name) {
		return "_root_." + t.names().Namespace + "." + leanName(name)
	}
	return leanName(name)
}

// hasMember tells if a type of the package has a member in Lean with the
// name: a field or a method of a struct, a case or a method of the sum
// type of an interface, or a name that Lean or go2lean makes for the type
// (madeName).
func (t *translator) hasMember(named *types.Named, name string) bool {
	named = named.Origin()
	if madeName(named, name) {
		return true
	}
	for i := 0; i < named.NumMethods(); i++ {
		if named.Method(i).Name() == name {
			return true
		}
	}
	switch u := named.Underlying().(type) {
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if u.Field(i).Name() == name {
				return true
			}
		}
	case *types.Interface:
		for i := 0; i < u.NumMethods(); i++ {
			if u.Method(i).Name() == name {
				return true
			}
		}
		for _, im := range t.implsOf(named.Obj()) {
			if im.Name() == name {
				return true
			}
		}
	}
	return false
}

// leanMadeNames are the names that Lean makes in the namespace of a
// structure (a struct) or of an inductive type (the sum type of an
// interface), as Lean 4.37 makes them. The names with a number
// (`rec_1`, `below_1`, `brecOn_1`, `_sizeOf_1`) are in madeName.
var leanMadeNames = map[string]bool{
	"mk": true, "rec": true, "recOn": true, "casesOn": true, "noConfusion": true, "noConfusionType": true,
	"ctorIdx": true, "ctorElim": true, "ctorElimType": true, "below": true, "brecOn": true, "sizeOf": true,
}

// madeName tells if Lean or go2lean makes a definition with the name in the
// namespace of the type (issue #107), besides its fields and methods:
//
//   - for a struct and for an interface, the names that Lean makes for a
//     structure and an inductive type (leanMadeNames);
//   - for an interface, the case nil and the function isNil of its sum type
//     (interfaceDecl);
//   - for a struct with a field that points to itself, chainLength,
//     chainLength_none and chainLength_some (structDecl);
//   - for a struct that is an error, errType_ok, errType_name, errType_error and
//     errType_unwrap (errTypeInstance).
//
// It does not depend on the package that translates the type, so a call
// of a method of another package of the program has the same name.
func madeName(named *types.Named, name string) bool {
	switch named.Underlying().(type) {
	case *types.Interface:
		return leanMadeNames[name] || leanNumbered(name) || name == "nil" || name == "isNil"
	case *types.Struct:
		if leanMadeNames[name] || leanNumbered(name) {
			return true
		}
		switch name {
		case "anyForm":
			return true
		case "chainLength", "chainLength_none", "chainLength_some", "chainLength_elem", "chainLength_elem_ptr":
			return hasLength(named)
		case "errType_name", "errType_error", "errType_unwrap", "errType_ok":
			errI := types.Universe.Lookup("error").Type().Underlying().(*types.Interface)
			return named.TypeParams().Len() == 0 && (types.Implements(named, errI) || types.Implements(types.NewPointer(named), errI))
		}
	}
	return false
}

// leanNumbered tells if Lean can make the name for a nested or a recursive
// type: rec_1, below_1, brecOn_1, and _sizeOf_1 and the others.
func leanNumbered(name string) bool {
	if strings.HasPrefix(name, "_sizeOf_") {
		return true
	}
	for _, p := range []string{"rec_", "below_", "brecOn_"} {
		if n, ok := strings.CutPrefix(name, p); ok && n != "" && strings.Trim(n, "0123456789") == "" {
			return true
		}
	}
	return false
}

// allParams gives the parameters of a function, with the receiver first.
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

// findInOut finds the slice parameters that each function writes: with
// a[i] = v, a swap, or by passing a to a function that writes that parameter.
// In Go the caller sees these writes, because a slice shares its memory. In
// the model a slice is a value, so the function returns the final value and
// the caller assigns it back. This is the same as Go if no other slice shares
// the memory, which the translator checks (see checkAliasing).
func (t *translator) findInOut(funcs []*ast.FuncDecl) {
	t.inout = map[*types.Func][]int{}
	t.paramUses, t.allUses = nil, nil
	if t.hasTrusted() {
		t.findParamUses()
	}
	for changed := true; changed; {
		changed = false
		for _, fd := range funcs {
			fn := t.funcObj(fd)
			params := allParams(fn.Type().(*types.Signature))
			written := map[types.Object]bool{}
			if docHas(fd.Doc, "//lean:trusted") {
				// No rule rejects the writes that this function misses.
				for i, use := range t.paramUses[fn] {
					written[params[i]] = use&usedWrite != 0
				}
			}
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				switch n := n.(type) {
				case *ast.AssignStmt:
					for _, l := range n.Lhs {
						if id := t.sharedRoot(l); id != nil {
							written[t.info.Uses[id]] = true
						}
					}
				case *ast.IncDecStmt:
					if id := t.sharedRoot(n.X); id != nil {
						written[t.info.Uses[id]] = true
					}
				case *ast.CallExpr:
					if isBuiltinCall(t.info, n, "copy") || isBuiltinCall(t.info, n, "delete") || isBuiltinCall(t.info, n, "clear") {
						// copy(dst, src) writes dst: the variable, a part of it
						// (dst[i:]) or a field. So does delete(s.m, k) with s.m.
						if id, _ := t.placeRoot(n.Args[0]); id != nil {
							written[t.info.Uses[id]] = true
						}
					}
					if place, _ := t.acquireHavoc(n); place != nil {
						// s.mu.Lock() and s.ready.Load() make *s unknown: they
						// write s (issues #147, #152).
						if id, _ := t.placeRoot(place); id != nil {
							written[t.info.Uses[id]] = true
						}
						if t.stateWrite(n) == nil {
							return true
						}
					}
					if op := t.stateWrite(n); op != nil {
						// b.WriteString(s) writes the buffer: through a pointer, or in a
						// field behind a pointer.
						if id := t.sharedRoot(op.recv); id != nil {
							written[t.info.Uses[id]] = true
						} else if id, ok := ast.Unparen(op.recv).(*ast.Ident); ok && (op.ptr || op.typ == "UrlValues") {
							written[t.info.Uses[id]] = true
						}
						// r.Read(p) and b.Read(p) write the memory of p: p, a part
						// of it (p[i:]) or a field (s.buf) is written (issue #141).
						for _, a := range op.slices() {
							if id, _ := t.placeRoot(a); id != nil {
								written[t.info.Uses[id]] = true
							}
						}
						return true
					}
					callee := t.calledFunc(n)
					if callee == nil {
						return true
					}
					args := n.Args
					if sel, ok := ast.Unparen(n.Fun).(*ast.SelectorExpr); ok && callee.Type().(*types.Signature).Recv() != nil {
						args = append([]ast.Expr{sel.X}, args...)
					}
					for _, i := range t.inoutOf(callee) {
						if i < len(args) && i != packedParam(n, callee) {
							// A variable, or the root of a place (issue #85):
							// p.items, a[:k], &x.f.
							if id, _ := t.placeRoot(t.inoutArg(args[i])); id != nil {
								written[t.info.Uses[id]] = true
							}
						}
					}
				}
				return true
			})
			t.movedWrites(fd, written)
			var idx []int
			for i, p := range params {
				if isHeapPtr(p.Type()) {
					continue // an address: the heap has the writes (issue #90)
				}
				switch p.Type().Underlying().(type) {
				case *types.Slice, *types.Pointer, *types.Map:
					if written[p] {
						idx = append(idx, i)
					}
				}
			}
			if len(idx) != len(t.inout[fn]) {
				t.inout[fn] = idx
				changed = true
			}
		}
	}
}

// typeOf gives the type of an expression, or nil if go/types records none:
// it records no type for a package name, as in pkg.Var, or for the v.(type)
// of a type switch. In an instance of a generic function with union
// constraints (mono.go), a type parameter is its type in the instance.
func (t *translator) typeOf(e ast.Expr) types.Type {
	if ty := t.info.Types[e].Type; ty != nil {
		return t.substType(ty)
	}
	return nil
}

// isPointer tells if an expression has a pointer type. A pointer to a
// type marked //lean:heap is not: it is an address, a plain value (issue
// #90).
func (t *translator) isPointer(e ast.Expr) bool {
	if typ := t.typeOf(e); typ != nil {
		if isHeapPtr(typ) {
			return false
		}
		_, ok := typ.Underlying().(*types.Pointer)
		return ok
	}
	return false
}

// isSliceOrMap tells if an expression has a slice or map type.
func (t *translator) isSliceOrMap(e ast.Expr) bool {
	if typ := t.typeOf(e); typ != nil {
		switch typ.Underlying().(type) {
		case *types.Slice, *types.Map:
			return true
		}
	}
	return false
}

// sharedRoot gives the root variable of an assignment target, if the
// target is memory that the root shares with other code: an element of a
// slice, or a value that a pointer points to. Else it gives nil: an
// assignment to a variable or to a field of a struct value is local.
func (t *translator) sharedRoot(l ast.Expr) *ast.Ident {
	shared := false
	e := l
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			if shared {
				return x
			}
			return nil
		case *ast.SelectorExpr:
			if t.isHeapPtrExpr(x.X) {
				return nil // a write of the heap (issue #90), not of the root
			}
			if t.isPointer(x.X) {
				shared = true
			}
			e = x.X
		case *ast.IndexExpr:
			if t.isSliceOrMap(x.X) {
				shared = true
			}
			e = x.X
		case *ast.SliceExpr:
			// a[i:j][k] = v (an alias, issue #86) writes a.
			e = x.X
		case *ast.StarExpr:
			if t.isHeapPtrExpr(x.X) {
				return nil
			}
			shared = true
			e = x.X
		default:
			return nil
		}
	}
}

func identOf(e ast.Expr) *ast.Ident {
	switch x := e.(type) {
	case *ast.Ident:
		return x
	case *ast.SelectorExpr:
		return x.Sel
	}
	return nil
}

// throughPointer tells if an assignment target is behind a pointer.
func (t *translator) throughPointer(l ast.Expr) bool {
	e := l
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.SelectorExpr:
			if t.isPointer(x.X) {
				return true
			}
			e = x.X
		case *ast.IndexExpr:
			e = x.X
		case *ast.StarExpr:
			return true
		default:
			return false
		}
	}
}

// calledFunc gives the function or method of the package that a call calls,
// or nil.
func (t *translator) calledFunc(c *ast.CallExpr) *types.Func {
	fun := ast.Unparen(c.Fun)
	// F[int](x): an explicit instantiation.
	switch ix := fun.(type) {
	case *ast.IndexExpr:
		if _, ok := t.info.Instances[identOf(ix.X)]; ok {
			fun = ix.X
		}
	case *ast.IndexListExpr:
		fun = ix.X
	}
	switch fn := fun.(type) {
	case *ast.Ident:
		if f, ok := t.info.Uses[fn].(*types.Func); ok && f.Pkg() == t.pkg {
			return f
		}
	case *ast.SelectorExpr:
		if sel, ok := t.info.Selections[fn]; ok && sel.Kind() == types.MethodVal {
			if f, ok := sel.Obj().(*types.Func); ok && f.Pkg() == t.pkg {
				return f
			}
		}
		// pkg.F of a standard library package with a model, or of another
		// package of the program.
		if f, ok := t.info.Uses[fn.Sel].(*types.Func); ok {
			if _, ok := t.stdModel(f); ok {
				return f
			}
			if t.isDep(f.Pkg()) {
				return f
			}
		}
		if sel, ok := t.info.Selections[fn]; ok && sel.Kind() == types.MethodVal {
			if f, ok := sel.Obj().(*types.Func); ok && t.isDep(f.Pkg()) {
				return f
			}
		}
	}
	return nil
}

// errorf records an error at the position of n and returns a placeholder,
// so that the translation can continue and find more errors.
func (t *translator) errorf(pos token.Pos, format string, args ...any) string {
	return t.record(&Error{Pos: t.fset.Position(pos), at: pos, Msg: fmt.Sprintf(format, args...)})
}

// record records an error and returns a placeholder, as errorf does.
func (t *translator) record(e *Error) string {
	if name := t.sysFile(e.Pos.Filename); name != filepath.Base(e.Pos.Filename) {
		e.file = name
	}
	t.errs = append(t.errs, e)
	return "sorry"
}

func (t *translator) run() (*Result, error) {
	t.writeElided()
	t.dropCompileChecks()
	names := t.names()
	ns := names.Namespace
	t.findSortTypes()
	t.scope = t.newScope()
	t.omitted = map[string]map[string]string{}
	t.checkImportedFlagInits()
	t.checkNetValues()
	t.checkNetip()
	t.checkCsv()
	t.checkJson()
	t.checkBase64()
	t.checkStdBuild()
	t.checkFlagMut()
	t.checkUrlValues()
	t.checkStdSentinels()
	t.checkAsmVars()

	var structs, ifaces []*ast.TypeSpec
	var funcs []*ast.FuncDecl
	var varDecls []*ast.GenDecl
	var inits []*ast.FuncDecl
	t.funcNames, t.pkgNames = map[string]bool{}, nil
	for _, f := range t.files {
		if t.fset.Position(f.Pos()).Filename == builtinsFile {
			continue
		}
		for _, d := range f.Decls {
			switch d := d.(type) {
			case *ast.FuncDecl:
				if d.Recv != nil {
					if !t.valueReceiver(d) {
						t.report(t.info.Defs[d.Name], d, "methods on types that are not structs")
						continue
					}
				}
				if d.Body == nil {
					if !t.trustedUses(t.info.Defs[d.Name]) {
						t.report(t.info.Defs[d.Name], d, "functions without a body, other than in the body of a //lean:trusted function")
					}
					continue
				}

				if d.Recv == nil && d.Name.Name == "init" {
					inits = append(inits, d)
					continue
				}
				if d.Name.Name == "_" {
					t.report(t.info.Defs[d.Name], d, "functions named _")
					continue
				}
				if t.collectDef(d) {
					continue // a definition for contracts (defs.go)
				}
				funcs = append(funcs, d)
				if d.Recv == nil {
					t.funcNames[d.Name.Name] = true
					t.pkgNames = nil
				}
			case *ast.GenDecl:
				switch d.Tok {
				case token.IMPORT, token.CONST:
					// Constants are folded where they are used.
				case token.VAR:
					varDecls = append(varDecls, d)
				case token.TYPE:
					for _, s := range d.Specs {
						ts := s.(*ast.TypeSpec)
						if _, ok := ts.Type.(*ast.InterfaceType); ok && !ts.Assign.IsValid() && ts.TypeParams == nil {
							ifaces = append(ifaces, ts)
							continue
						}
						if !ts.Assign.IsValid() && plainNamed(t.info.Defs[ts.Name].Type()) {
							structs = append(structs, ts)
							continue
						}
						if _, ok := ts.Type.(*ast.StructType); !ok || ts.Assign.IsValid() {
							t.report(t.info.Defs[ts.Name], ts, "type declarations other than structs and the named types of basic types, slices, arrays, maps and functions")
							continue
						}
						structs = append(structs, ts)
					}
				}
			}
		}
	}

	// The functions of concurrent programs are translated to state machines.
	sysEntries, sysMembers := t.systemFuncs(funcs)
	t.hasSystem = len(sysEntries) > 0
	sysOnly := t.sysOnly(funcs, sysEntries, sysMembers)
	structs = t.seqStructs(structs, t.files, sysOnly)
	var seq []*ast.FuncDecl
	for _, fd := range funcs {
		if !sysOnly[fd] {
			seq = append(seq, fd)
		}
	}
	allFuncs := funcs
	funcs = t.order(seq)
	t.findInOut(funcs)
	t.splitConds(funcs)
	t.findHandOut(funcs)
	for _, g := range varDecls {
		t.checkHandOut(g)
	}
	t.findAppendRet(funcs)
	t.findInputs(funcs, nil)
	t.findStateVars(varDecls, allFuncs)
	t.findTree(funcs)
	t.checkOmittedStorage(varDecls, allFuncs, funcs, inits)
	t.checkNodeConversions()
	t.checkNodeCopies()
	t.findHeap(funcs)
	// After findHeap: crossMethod needs what each method does to the state.
	for _, file := range t.files {
		for _, d := range file.Decls {
			if g, ok := d.(*ast.GenDecl); ok && g.Tok == token.VAR {
				t.checkFmtHooks(g)
			} else {
				t.checkDeclTypeArgs(d)
			}
		}
	}
	t.findHeapEffects(funcs)
	t.checkHeapSystem(allFuncs, sysMembers)
	t.checkSysOverlap(allFuncs, sysOnly)
	t.checkStateSync(funcs)
	t.checkReadVars(varDecls)
	t.checkReadKeepers()
	t.checkStringArgs()
	vars := t.pkgVars(varDecls, allFuncs, inits)
	t.checkTree(funcs, t.opts.Imported) // after pkgVars, which finds the sentinels
	t.dropFailedUnreachable()
	t.checkFirstReads()
	t.checkFirstAnyMaps()
	t.findPackageViews(funcs)
	t.findHeapInsts(funcs)
	t.findCodeGets()

	var b strings.Builder
	b.WriteString(GenHeader)
	fmt.Fprintf(&b, "-- The model of package %s. `go2lean gen` overwrites this file.\n", t.pkg.Name())
	// The regexp model uses the Unicode tables for replacement names.
	// Import only the prerequisites here to avoid a cycle through Go2Lean.
	if t.opts.Lib && t.pkg.Name() == "unicode" {
		b.WriteString("import Go2Lean.Unsigned\nimport Go2Lean.Sub\nimport Go2Lean.Tactic\n")
	} else {
		b.WriteString("import Go2Lean\n")
	}
	b.WriteString("@@DEPS@@\nopen Go2Lean Std.WP\n\n")
	b.WriteString("set_option linter.unusedVariables false\n\n")
	fmt.Fprintf(&b, "namespace %s\n", ns)

	res := &Result{Names: names, Package: t.pkg}
	var namedOK []*types.TypeName
	for _, s := range structs {
		if obj := t.info.Defs[s.Name].(*types.TypeName); heapTagged(obj) && !t.scope.dropped[obj] {
			n := s.Name.Name
			fmt.Fprintf(&b, "\n/-- The tag of the addresses of `%s` (`Ref`). `%s` itself cannot be the tag, because it holds such an address in a type of its own fields. -/\ninductive %s%s%s where\n  deriving Repr\n", n, n, leanName(n), HeapTag(obj), tagParams(obj))
		}
	}
	for _, s := range t.orderStructs(structs) {
		obj := t.info.Defs[s.Name].(*types.TypeName)
		var text string
		if _, isStruct := obj.Type().Underlying().(*types.Struct); !isStruct {
			if t.scope.dropped[obj] || !t.attempt(obj, s, func() {
				if heapNamed(obj.Type()) != nil {
					t.heapNeeds(s, "//lean:heap on a type that is not a struct")
				}
				text = t.namedDecl(s)
			}) {
				continue
			}
			b.WriteString("\n")
			b.WriteString(text)
			namedOK = append(namedOK, obj)
			continue
		}
		if t.scope.dropped[obj] || !t.attempt(obj, s, func() {
			if heapNamed(obj.Type()) != nil {
				t.checkHeapType(s)
			}
			text = t.structDecl(s)
		}) {
			continue
		}
		b.WriteString("\n")
		b.WriteString(text)
		res.Structs = append(res.Structs, obj)
	}
	for _, tn := range heapTypes(res.Structs) {
		if isGenericType(tn) {
			t.genericStores = append(t.genericStores, tn)
		} else {
			t.heapStores = append(t.heapStores, tn)
		}
	}

	t.checkOmittedState()
	t.anyStructs, t.anyNamed = res.Structs, namedOK
	b.WriteString("@@ANY@@")
	for _, is := range ifaces {
		obj := t.info.Defs[is.Name]
		var text string
		if t.scope.dropped[obj] || !t.attempt(obj, is, func() { text = t.interfaceDecl(is) }) {
			continue
		}
		b.WriteString("\n")
		b.WriteString(text)
	}

	// The ErrType instance of an error type comes after its methods.
	pendingErr := t.errMethods()
	for tn := range pendingErr {
		if t.scope.dropped[tn] {
			delete(pendingErr, tn)
		}
	}
	late := &lateVars{t: t, needs: map[types.Object]map[*types.TypeName]bool{}}
	for _, vs := range vars {
		obj := t.objOf(vs)
		var text string
		if t.scope.dropped[obj] || !t.attempt(obj, vs, func() { text = t.pkgVarDecl(vs) }) {
			continue
		}
		if late.add(vs, text, pendingErr) {
			continue
		}
		b.WriteString("\n")
		b.WriteString(text)
	}
	// The init functions run after the variables have their values.
	before := b.Len()
	b.WriteString(t.initSection(inits))
	// The state of the package (issue #90, #134): the stores of the marked
	// types, and the variables that change, with their values after the
	// init functions. Then the definitions for contracts, which read it.
	if t.hasState() {
		b.WriteString(t.memOfDecl(t.genericStores))
		b.WriteString(t.memDecl(t.heapStores, t.stateFields()))
	}
	t.checkPackageStartup()
	b.WriteString(t.leanDefsText())
	late.checkEarly(inits, b.String()[before:], pendingErr)

	t.noErrType = pendingErr
	t.dispatched = map[string]bool{}
	written := func(fobj *types.Func) {
		for _, tn := range sortedTypeNames(pendingErr) {
			ms := pendingErr[tn]
			for i, m := range ms {
				if m == fobj {
					ms = append(ms[:i:i], ms[i+1:]...)
					break
				}
			}
			pendingErr[tn] = ms
			if len(ms) == 0 {
				b.WriteString(t.errTypeInstance(tn))
				delete(pendingErr, tn)
			}
		}
		b.WriteString(late.ready(pendingErr))
	}
	for _, fd := range funcs {
		fobj := t.funcObj(fd)
		if c := t.rec[fobj]; c != nil {
			// The functions that call each other are one definition.
			if fd == c.funcs[0] {
				text, made := t.cycleDecls(c)
				late.check(fd, text)
				b.WriteString(text)
				res.Funcs = append(res.Funcs, made...)
				for _, fn := range made {
					written(fn.Obj)
				}
			}
			continue
		}
		if t.scope.dropped[fobj] {
			continue
		}
		if a := t.asserts.of(fd); a != nil {
			var text string
			if t.attempt(fobj, fd, func() { text = t.errAssertDecl(a, fd) }) {
				b.WriteString(text)
			}
			continue
		}
		var text strings.Builder
		var made []Func
		// A function that nothing reachable uses is left out if it does not
		// translate, and so are the dispatchers that it asked for.
		dispatched := maps.Clone(t.dispatched)
		if !t.attempt(fobj, fd, func() {
			// The dispatchers of the interface methods that fd calls come first.
			text.WriteString(t.dispatchers(fd))
			insts := t.monoInstances(fobj)
			if insts == nil {
				insts = []monoInst{{}}
			}
			for _, in := range insts {
				t.typeSubst, t.monoSuffix = in.subst, in.suffix
				fn := t.funcDecl(fd)
				t.typeSubst, t.monoSuffix = nil, ""
				text.WriteString("\n")
				text.WriteString(fn.text)
				made = append(made, t.madeFunc(fd, fn))
			}
			late.check(fd, text.String())
		}) {
			t.dispatched = dispatched
			continue
		}
		b.WriteString(text.String())
		res.Funcs = append(res.Funcs, made...)
		written(fobj)
	}
	late.checkLeft()
	for _, e := range sysEntries {
		b.WriteString("\n")
		b.WriteString(t.systemDecl(e, allFuncs))
		res.Systems = append(res.Systems, leanName(e.Name.Name))
		for _, d := range t.directives(e.Doc) {
			if d.kind == "terminates" {
				res.Terminating = append(res.Terminating, leanName(e.Name.Name))
			}
		}
	}
	res.Always, res.SystemRuns = t.always, t.sysRuns
	for i := range res.SystemRuns {
		res.SystemRuns[i].Strings = t.sysStrings
	}
	modules := t.leanImports()
	if len(t.errs) == 0 && t.importsModules(modules) {
		b.WriteString("\n" + t.checkImportsText(modules))
	}
	fmt.Fprintf(&b, "\nend %s\n", ns)

	t.checkUnusedDirectives()
	t.checkLostLines()
	t.genText = b.String()

	if len(t.errs) > 0 {
		sort.SliceStable(t.errs, func(i, j int) bool {
			a, b := t.errs[i].Pos, t.errs[j].Pos
			if a.Filename != b.Filename {
				return a.Filename < b.Filename
			}
			if a.Line != b.Line {
				return a.Line < b.Line
			}
			return a.Column < b.Column
		})
		errs := make([]error, len(t.errs))
		for i, e := range t.errs {
			errs[i] = e
		}
		return nil, errors.Join(errs...)
	}
	var deps []Dep
	for path, p := range t.deps {
		deps = append(deps, Dep{Path: path, Names: t.depNames(p)})
	}
	sort.Slice(deps, func(i, j int) bool { return deps[i].GenModule < deps[j].GenModule })
	imports := ""
	for _, d := range deps {
		imports += "import " + d.GenModule + "\n"
	}
	var libs []string
	for l := range t.libs {
		libs = append(libs, l)
	}
	sort.Strings(libs)
	for _, l := range libs {
		// The proofs register the contracts for the proofs of the callers.
		imports += "import " + LibRoot + ".Proofs." + l + "\n"
	}
	for _, m := range modules {
		imports += "import " + m + "\n"
	}
	res.Deps = deps
	for _, p := range t.programImports() {
		res.Program = append(res.Program, Dep{Path: p.Path(), Names: t.depNames(p)})
	}
	res.State = len(t.stateFields()) > 0 || len(t.packageViews) > 0
	res.MemName = t.memName()
	res.kept, res.why = t.keptNames(res, namedOK), t.whyNames()
	t.capTainted()
	res.anyMaps, res.dispatched = taintNames(t.anyMapUsers()), t.dispatched
	res.capTaint, res.capHidden, res.readTaint = taintNames(t.capTaint), taintNames(t.capHidden), taintNames(t.readTaint)
	t.sortTainted()
	res.sortTaint, res.unixTaint = taintNames(t.sortTaint), taintNames(t.unixTaint)
	res.recTaint = t.recTaintNames()
	t.orderTainted()
	res.stopTaint, res.orderTaint = taintNames(t.stopTaint), taintNames(t.orderTaint)
	res.recovers, res.deferTaint = t.recoverNames(), t.panicDeferNames()
	res.Gen = strings.Replace(b.String(), "@@DEPS@@\n", imports, 1)
	res.Gen = strings.Replace(res.Gen, "@@ANY@@", t.anyDecl(res.Structs, namedOK), 1)
	if !t.opts.Lib {
		// The proof is about the Unicode tables of the target Go (#469).
		res.Unicode = UnicodeUses(res.Gen)
		if note := AssumptionNote(res.Unicode); note != "" {
			const mark = "`go2lean gen` overwrites this file.\n"
			res.Gen = strings.Replace(res.Gen, mark, mark+"-- Unicode: this model "+note+".\n", 1)
		}
	}
	if t.usesAny {
		res.Any = t.anyCases(res.Structs, namedOK)
	}
	res.ExportedVars = t.exportedConstVars(res.Gen)
	res.OmittedFields = t.omittedNames()
	res.HasOmitted = t.hasOmitted
	return res, nil
}

// madeFunc gives the translated function fn of fd for the result.
func (t *translator) madeFunc(fd *ast.FuncDecl, fn funcOut) Func {
	fobj := t.funcObj(fd)
	hasLoop := false
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		switch n.(type) {
		case *ast.ForStmt, *ast.RangeStmt:
			hasLoop = true
		}
		return !hasLoop
	})
	if fd.Recv != nil && len(fn.params) > 0 {
		if t.errPre == nil {
			t.errPre = map[*types.Func]*errPre{}
		}
		t.errPre[fobj] = &errPre{Params: fn.params, Pre: fn.pre}
	}
	t.recTainted()
	outer := ""
	if l := t.lifted[fobj.Name()]; l != nil && fd.Recv == nil {
		outer = l.outer
	}
	nilCopy := ""
	if fd.Recv == nil {
		nilCopy = t.nilCopies[fobj.Name()]
	}
	return Func{TypeBinders: fn.tbinders, TypeParams: fn.tparams, Lifted: outer, Recurses: t.recTaint[fobj], Name: fn.name, Params: fn.params, Switches: fn.switches, SwitchDefs: fn.switchDefs, Obj: fobj, omits: t.omitsField,
		NilCopy: nilCopy,
		InOut:   t.inout[fobj], HasLoop: hasLoop, Trusted: fn.trusted, Input: t.inputs[fobj], Heap: t.heapFuncs[fobj], Tree: t.takesTree(fobj),
		Pre: fn.pre, Post: fn.post, MayPanic: fn.mayPanic, MayBlock: fn.mayBlock, OnPanic: fn.onPanic, Pos: t.fset.Position(fd.Pos()),
		Panicking: !fn.trusted && t.recovers(fobj), Recovers: t.recoverDefer(fd) != nil, HeapContract: fn.heapContract, Defs: fn.defs, Binders: fn.binders, ResultType: fn.resultType}
}

// order sorts the functions so that each function comes after the functions
// that it calls, because Lean requires a definition before its use. The
// functions that call each other are together (recursion.go).
func (t *translator) order(funcs []*ast.FuncDecl) []*ast.FuncDecl {
	edges := t.findCycles(funcs)
	done := map[*ast.FuncDecl]bool{}
	inSeq := map[*ast.FuncDecl]bool{}
	for _, fd := range funcs {
		inSeq[fd] = true
	}
	open := map[*ast.FuncDecl]bool{} // visit has begun, and they are not in out
	var reachesOpen func(fd *ast.FuncDecl, seen map[*ast.FuncDecl]bool) bool
	reachesOpen = func(fd *ast.FuncDecl, seen map[*ast.FuncDecl]bool) bool {
		if open[fd] {
			return true
		}
		if seen[fd] {
			return false
		}
		seen[fd] = true
		return slices.ContainsFunc(edges[fd], func(e callEdge) bool { return reachesOpen(e.to, seen) })
	}
	var out []*ast.FuncDecl
	var visit func(fd *ast.FuncDecl)
	visit = func(fd *ast.FuncDecl) {
		if done[fd] {
			return
		}
		// The functions of a cycle come together, after what they use.
		group := []*ast.FuncDecl{fd}
		if c := t.rec[t.funcObj(fd)]; c != nil {
			group = c.funcs
		}
		for _, g := range group {
			done[g], open[g] = true, true
		}
		for _, g := range group {
			for _, e := range edges[g] {
				visit(e.to)
			}
		}
		// An error type that the body can make an error of needs its instance before, but a
		// function still comes after those that it calls.
		for _, g := range group {
			for _, m := range t.errMethodsIn(g) {
				if inSeq[m] && !done[m] && !reachesOpen(m, map[*ast.FuncDecl]bool{}) {
					visit(m)
				}
			}
		}
		for _, g := range group {
			delete(open, g)
		}
		out = append(out, group...)
	}
	// The Error and Unwrap methods of the error types come first, because
	// the ErrType instance of a type comes after them, and a function that
	// uses a value of the type as an error needs the instance.
	for _, fd := range funcs {
		if fd.Recv != nil && (fd.Name.Name == "Error" || fd.Name.Name == "Unwrap") {
			if sig := t.funcObj(fd).Type().(*types.Signature); sig.Recv() != nil {
				rt := sig.Recv().Type()
				if p, ok := rt.(*types.Pointer); ok {
					rt = p.Elem()
				}
				if t.errTypeOf(rt) != nil {
					visit(fd)
				}
			}
		}
	}
	for _, fd := range funcs {
		visit(fd)
	}
	return out
}

// errMethodsIn gives the Error and Unwrap methods of the error types of the package that an
// expression in the body of fd has. The type of its own receiver is not one: the instance of the
// type comes after both methods in any order.
func (t *translator) errMethodsIn(fd *ast.FuncDecl) (out []*ast.FuncDecl) {
	if fd.Body == nil {
		return nil
	}
	seen := map[*types.TypeName]bool{}
	if recv := t.funcObj(fd).Signature().Recv(); recv != nil && (fd.Name.Name == "Error" || fd.Name.Name == "Unwrap") {
		if tn := t.errTypeOf(recv.Type()); tn != nil {
			seen[tn] = true
		}
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		e, ok := n.(ast.Expr)
		if !ok {
			return true
		}
		ty := t.typeOf(e)
		if ty == nil {
			return true
		}
		if tn := t.errTypeOf(ty); tn != nil && !seen[tn] {
			seen[tn] = true
			for _, m := range []string{"Error", "Unwrap"} {
				if fd := t.methodDecl(tn, m); fd != nil {
					out = append(out, fd)
				}
			}
		}
		return true
	})
	return out
}

// orderStructs sorts the struct types so that each type comes after the
// types of its fields.
func (t *translator) orderStructs(structs []*ast.TypeSpec) []*ast.TypeSpec {
	byObj := map[types.Object]*ast.TypeSpec{}
	for _, s := range structs {
		byObj[t.info.Defs[s.Name]] = s
	}
	seen := map[*ast.TypeSpec]bool{}
	var out []*ast.TypeSpec
	var visit func(s *ast.TypeSpec)
	visit = func(s *ast.TypeSpec) {
		if seen[s] {
			return
		}
		seen[s] = true
		ast.Inspect(s.Type, func(n ast.Node) bool {
			if t.omittedField(s, n) {
				return false // the structure does not name the type of the field
			}
			if p, ok := n.(*ast.StarExpr); ok {
				// Ref T.Tag' does not name the structure T.
				if tn := heapPtrElem(t.info.TypeOf(p)); tn != nil && heapTagged(tn.Obj()) {
					return false
				}
			}
			if id, ok := n.(*ast.Ident); ok {
				if dep, ok := byObj[t.info.Uses[id]]; ok {
					visit(dep)
				}
			}
			return true
		})
		out = append(out, s)
	}
	for _, s := range structs {
		visit(s)
	}
	return out
}

// namedDecl translates `type ID string`, `type IDs []string` and the other
// named types that are not structs: a Lean abbreviation, so that the type has
// the operations and instances of its underlying type, and a method is a
// function `ID.M`.
func (t *translator) namedDecl(s *ast.TypeSpec) string {
	t.noAny = true
	defer func() { t.noAny = false }()
	obj := t.info.Defs[s.Name].(*types.TypeName)
	u := obj.Type().Underlying()
	params, goParams := "", ""
	if named, ok := obj.Type().(*types.Named); ok && named.TypeParams().Len() > 0 {
		var goNames []string
		for tp := range named.TypeParams().TypeParams() {
			goNames = append(goNames, tp.Obj().Name()+" "+types.TypeString(tp.Constraint(), t.qualifier))
		}
		params, goParams = t.typeParamBinders(named, s), "["+strings.Join(goNames, ", ")+"]"
	}
	return fmt.Sprintf("/-- `type %s%s %s` -/\nabbrev %s%s := %s\n", s.Name.Name, goParams, types.TypeString(u, t.qualifier), leanName(s.Name.Name), params, t.leanType(u, s))
}

// typeParamBinders gives the Lean binders of the type parameters of a generic
// type, with a space before them: ` (K V : Type) [Inhabited K] …`.
func (t *translator) typeParamBinders(named *types.Named, at ast.Node) string {
	var names, insts []string
	for tp := range named.TypeParams().TypeParams() {
		names = append(names, typeParamName(tp))
		insts = append(insts, t.constraintInstances(tp, at)...)
	}
	return " (" + strings.Join(names, " ") + " : Type) " + strings.Join(insts, " ")
}

func (t *translator) structDecl(s *ast.TypeSpec) string {
	t.noAny = true
	obj := t.info.Defs[s.Name].(*types.TypeName)
	st := obj.Type().Underlying().(*types.Struct)
	t.ns, _ = obj.Type().(*types.Named)
	defer func() { t.noAny, t.ns = false, nil }()
	var b strings.Builder
	if heapNamed(obj.Type()) != nil {
		fmt.Fprintf(&b, "/-- `type %s struct` (`//lean:heap`: its values are in the heap) -/\n", s.Name.Name)
	} else {
		fmt.Fprintf(&b, "/-- `type %s struct` -/\n", s.Name.Name)
	}
	tparams := ""
	if named, ok := obj.Type().(*types.Named); ok && named.TypeParams().Len() > 0 {
		tparams = t.typeParamBinders(named, s)
	}
	fmt.Fprintf(&b, "structure %s%s where\n", leanName(s.Name.Name), tparams)
	for i := 0; i < st.NumFields(); i++ {
		f := st.Field(i)
		if f.Embedded() {
			t.unsupportedFix(s, "embedded fields",
				fmt.Sprintf("embedded field %s of type %s in struct %s", f.Name(), types.TypeString(f.Type(), t.qualifier), s.Name.Name),
				embeddedFix(f, s.Name.Name, t.qualifier))
			continue
		}
		if f.Name() == "_" {
			// A blank field takes part in a positional literal and a copy,
			// but not in ==, and no code can read it (issue #341).
			t.unsupported(s, "a blank field (_ "+types.TypeString(f.Type(), t.qualifier)+") in struct "+s.Name.Name+": Go does not compare it with ==, and a positional literal sets it, so the model has no faithful field for it (name the field, or remove it)")
			continue
		}
		before, ty, zero := len(t.errs), "", ""
		if other := cycleThrough(obj, f.Type()); other != nil {
			t.unsupportedFix(s, "structs that contain each other",
				fmt.Sprintf("the field %s of %s names %s, and the fields of %s lead back to %s: Lean defines a structure from the ones before it, so it has no order for these (issue #1810)", f.Name(), s.Name.Name, other.Name(), other.Name(), s.Name.Name),
				"Mark the structs with //lean:heap and use pointers to them, or remove a field of the cycle.")
		} else if other := otherInstance(obj, f.Type()); other != nil {
			t.unsupportedFix(s, "a generic struct that contains itself with other type arguments",
				fmt.Sprintf("the field %s of %s names %s, the struct itself with other type arguments: Lean cannot define it (issue #1816)", f.Name(), s.Name.Name, types.TypeString(other, t.qualifier)),
				"Use the type parameters of the struct in their order, or remove the field.")
		} else if self := t.selfNamed(f.Type()); self != nil && t.omitNamed(obj, f) {
			n := self.Obj().Name()
			t.unsupported(s, "a field with the type "+n+", which contains itself through a slice, an array, a map or a function: Lean cannot define "+n)
		} else {
			ty, zero = t.leanType(f.Type(), s), t.zero(f.Type(), s)
		}
		if len(t.errs) > before && t.omitField(obj, f) {
			// The model has the other fields (omitted_field.go).
			if t.omitted[obj.Name()] == nil {
				t.omitted[obj.Name()] = map[string]string{}
			}
			why := oneLine(t.errs[before])
			t.omitted[obj.Name()][f.Name()] = why
			t.errs = t.errs[:before]
			fmt.Fprintf(&b, "  -- The model leaves out the field %s: %s.\n", f.Name(), why)
			continue
		}
		if raw, _ := rawField(obj.Type(), f.Name()); raw {
			b.WriteString(t.rawFieldDecl(f, s))
			continue
		}
		fmt.Fprintf(&b, "  %s : %s := %s\n", leanField(f.Name()), ty, zero)
	}
	// Lean derives Inhabited from the `default` of the field types, which is
	// not the zero value of a field of a fixed array type (issue #388). Such
	// a structure has the instance {}: its field defaults, which are the
	// zero values.
	zeroInst := false
	for i := 0; i < st.NumFields(); i++ {
		if !st.Field(i).Embedded() && !t.defaultIsZero(st.Field(i).Type()) {
			zeroInst = true
		}
	}
	// Lean cannot derive DecidableEq for a structure that contains itself,
	// or for one that contains such a structure.
	var selfPtr []string
	if heapNamed(obj.Type()) == nil {
		selfPtr = selfPointers(obj.Type().(*types.Named))
	}
	var derives []string
	if named, ok := obj.Type().(*types.Named); ok && named.TypeParams().Len() > 0 {
		// A generic structure: Lean derives Inhabited from the instances of
		// its parameters.
	} else if containsFunc(obj.Type(), map[types.Type]bool{}) {
		// A Lean function has no Repr and no DecidableEq, and Go cannot
		// compare such a struct either.
	} else if containsGeneric(obj.Type(), map[types.Type]bool{}) {
		// A generic structure derives neither (above), so a structure that
		// holds one cannot. A comparison of two is an error (expr.go).
	} else if len(selfPtr) > 0 || heapNamed(obj.Type()) != nil && heapPointsTo(obj.Type(), obj) || containsRecursive(obj.Type(), map[types.Type]bool{}) || containsMap(obj.Type(), map[types.Type]bool{}) ||
		containsError(obj.Type(), map[types.Type]bool{}) || holdsAny(obj.Type()) || containsFloat(obj.Type(), map[types.Type]bool{}) ||
		containsBigInt(obj.Type(), map[types.Type]bool{}) || containsHTTPHandler(obj.Type()) {
		// GoMap has no DecidableEq, and Go cannot compare such a struct
		// either. Err has none: two errors of errors.New with the same text
		// are not equal in Go. GoAny has none for the same reason. BigInt has none: the pointers of two big.Int
		// with the same value are not equal in Go. An http.Handler has none (issue #1906).
		derives = append(derives, "Repr")
	} else {
		derives = append(derives, "Repr", "DecidableEq")
	}
	if !zeroInst {
		derives = append(derives, "Inhabited")
	}
	if len(derives) > 0 {
		b.WriteString("  deriving " + strings.Join(derives, ", ") + "\n")
	}
	if zeroInst {
		self := leanName(s.Name.Name)
		if tparams != "" {
			var names []string
			for i := 0; i < obj.Type().(*types.Named).TypeParams().Len(); i++ {
				names = append(names, typeParamName(obj.Type().(*types.Named).TypeParams().At(i)))
			}
			self = "(" + self + " " + strings.Join(names, " ") + ")"
		}
		fmt.Fprintf(&b, "\n/-- The zero value of `%s`: its fields have the zero values of Go, which `default` of a fixed array does not give (issue #388). -/\ninstance%s : Inhabited %s := ⟨{}⟩\n", s.Name.Name, tparams, self)
	}
	b.WriteString(t.rawFieldFuncs(obj, tparams, s))
	if heapNamed(obj.Type()) == nil {
		b.WriteString(t.chainLength(obj, tparams))
	}
	return b.String()
}

// constraintInstances gives the Lean instance binders for a type parameter:
// [Inhabited T] for the zero value, [DecidableEq T] for comparable, and
// also [GoOrdered T] for cmp.Ordered. For a union of integer types it is
// [GoInteger T], the conversions. Other constraints are not supported yet.
func (t *translator) constraintInstances(tp *types.TypeParam, at ast.Node) []string {
	n := typeParamName(tp)
	out := []string{"[Inhabited " + n + "]"}
	iface, ok := tp.Constraint().Underlying().(*types.Interface)
	if a := t.unequalArgOf(tp); a != nil && types.Comparable(tp) {
		t.unsupportedFix(at, "a type parameter of generic code with == that gets a float or an interface",
			"the type parameter "+tp.Obj().Name()+" gets "+typeString(a.ty, t.qualifier)+", at "+t.filePos(a.at.Pos())+" (also in code that is left out of the model): the model has an equality for the values, and a NaN is not equal to itself, and == of an interface can panic (issue #1778)",
			"Use the generic code with other types only, or write the function for the float or the interface.")
		return out
	}
	switch {
	case ok && iface.Empty():
	case ok && iface.NumMethods() == 0 && iface.IsComparable() &&
		types.Identical(tp.Constraint(), types.Universe.Lookup("comparable").Type()):
		out = append(out, "[DecidableEq "+n+"]")
	case isOrdered(tp):
		out = append(out, "[DecidableEq "+n+"]", "[GoOrdered "+n+"]")
	case isIntegerUnion(tp):
		out = append(out, "[DecidableEq "+n+"]", "[GoInteger "+n+"]")
	default:
		t.unsupported(at, "the constraint "+types.TypeString(tp.Constraint(), t.qualifier)+" (any, comparable, cmp.Ordered and a union of integer types are supported)")
	}
	return out
}

// isOrdered tells if a type is a type parameter with the constraint
// cmp.Ordered, or another one with the same types (issue #1566): the name of a
// constraint means nothing in Go. Its values have <, as the integer types and
// string have.
func isOrdered(ty types.Type) bool {
	tp, ok := ty.(*types.TypeParam)
	if !ok {
		return false
	}
	if named, ok := types.Unalias(tp.Constraint()).(*types.Named); ok && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == "cmp" && named.Obj().Name() == "Ordered" {
		return true
	}
	kinds := map[types.BasicKind]bool{}
	return tildeKinds(tp.Constraint(), kinds) && len(kinds) == len(orderedKinds) &&
		!slices.ContainsFunc(orderedKinds, func(k types.BasicKind) bool { return !kinds[k] })
}

// orderedKinds are the types of cmp.Ordered, each with a ~.
var orderedKinds = []types.BasicKind{
	types.Int, types.Int8, types.Int16, types.Int32, types.Int64,
	types.Uint, types.Uint8, types.Uint16, types.Uint32, types.Uint64, types.Uintptr,
	types.Float32, types.Float64, types.String,
}

// tildeKinds adds the types of a constraint to kinds. It gives false if the constraint is not
// only a union of ~T for basic types T, or of such constraints.
func tildeKinds(ty types.Type, kinds map[types.BasicKind]bool) bool {
	if u, ok := types.Unalias(ty).(*types.Union); ok {
		for term := range u.Terms() {
			if b, ok := term.Type().(*types.Basic); ok && term.Tilde() {
				kinds[b.Kind()] = true
			} else if !types.IsInterface(term.Type()) || !tildeKinds(term.Type(), kinds) {
				return false
			}
		}
		return true
	}
	// More than one embedded type is an intersection.
	iface, ok := ty.Underlying().(*types.Interface)
	return ok && iface.NumMethods() == 0 && iface.NumEmbeddeds() == 1 && tildeKinds(iface.EmbeddedType(0), kinds)
}

// containsMap tells if a type contains a map.
func containsMap(ty types.Type, seen map[types.Type]bool) bool {
	switch u := ty.(type) {
	case *types.Map:
		return true
	case *types.Pointer:
		return containsMap(u.Elem(), seen)
	case *types.Slice:
		return containsMap(u.Elem(), seen)
	case *types.Array:
		return containsMap(u.Elem(), seen)
	case *types.Named:
		if seen[u] {
			return false
		}
		seen[u] = true
		return containsMap(u.Underlying(), seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if containsMap(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}

// containsFunc tells if a value of the type holds a function value (issue
// #91): a function type, or a struct, an array, a slice, a map or a pointer
// with one. Lean has no Repr and no DecidableEq for a function, so a
// structure with one derives neither, and neither does a structure that
// holds it. Go cannot compare such a struct either.
func containsFunc(ty types.Type, seen map[types.Type]bool) bool {
	switch u := ty.(type) {
	case *types.Signature:
		return true
	case *types.Pointer:
		return containsFunc(u.Elem(), seen)
	case *types.Slice:
		return containsFunc(u.Elem(), seen)
	case *types.Array:
		return containsFunc(u.Elem(), seen)
	case *types.Map:
		return containsFunc(u.Key(), seen) || containsFunc(u.Elem(), seen)
	case *types.Alias:
		return containsFunc(types.Unalias(u), seen)
	case *types.Named:
		if seen[u] {
			return false
		}
		seen[u] = true
		return containsFunc(u.Underlying(), seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if containsFunc(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}

// containsGeneric tells if a type contains an instance of a generic struct,
// also behind a pointer.
func containsGeneric(ty types.Type, seen map[types.Type]bool) bool {
	switch u := types.Unalias(ty).(type) {
	case *types.Pointer:
		return containsGeneric(u.Elem(), seen)
	case *types.Slice:
		return containsGeneric(u.Elem(), seen)
	case *types.Array:
		return containsGeneric(u.Elem(), seen)
	case *types.Map:
		return containsGeneric(u.Key(), seen) || containsGeneric(u.Elem(), seen)
	case *types.Named:
		if _, ok := u.Underlying().(*types.Struct); ok && u.TypeArgs().Len() > 0 {
			return true
		}
		if seen[u] {
			return false
		}
		seen[u] = true
		return containsGeneric(u.Underlying(), seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if containsGeneric(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}

// comparesFloat tells if == on ty compares a float: ty is a float, or an array
// or a struct with one in it. Unlike containsFloat, it does not look behind a
// pointer.
func (t *translator) comparesFloat(ty types.Type) bool {
	ty = types.Unalias(t.substType(ty))
	if isTypeParam(ty) {
		return false
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return u.Info()&(types.IsFloat|types.IsComplex) != 0
	case *types.Array:
		return u.Len() != 0 && t.comparesFloat(u.Elem())
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if t.comparesFloat(u.Field(i).Type()) {
				return true
			}
		}
	}
	return false
}

// containsFloat tells if a type contains a float: Lean has no DecidableEq
// for a Float, and Go compares floats by value (NaN != NaN), so the model
// cannot compare such a struct either.
func containsFloat(ty types.Type, seen map[types.Type]bool) bool {
	switch u := ty.(type) {
	case *types.Basic:
		return u.Info()&types.IsFloat != 0
	case *types.Pointer:
		return containsFloat(u.Elem(), seen)
	case *types.Slice:
		return containsFloat(u.Elem(), seen)
	case *types.Array:
		return containsFloat(u.Elem(), seen)
	case *types.Map:
		return containsFloat(u.Elem(), seen)
	case *types.Named:
		if seen[u] {
			return false
		}
		seen[u] = true
		return containsFloat(u.Underlying(), seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if containsFloat(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}

// containsRecursive tells if a type contains a struct type that contains
// itself through a pointer.
func containsRecursive(ty types.Type, seen map[types.Type]bool) bool {
	switch u := ty.(type) {
	case *types.Pointer:
		if isHeapPtr(u) {
			return false // an address: the value holds no other node
		}
		return containsRecursive(u.Elem(), seen)
	case *types.Slice:
		return containsRecursive(u.Elem(), seen)
	case *types.Array:
		return containsRecursive(u.Elem(), seen)
	case *types.Named:
		if on, ok := seen[u]; ok {
			return on
		}
		seen[u] = true // on the path to here
		found := containsRecursive(u.Underlying(), seen)
		seen[u] = false
		return found
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if containsRecursive(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}

// checkUnusedDirectives reports //lean: comments that the translator did not
// read, for example a contract in the wrong place.
func (t *translator) checkUnusedDirectives() {
	for _, f := range t.files {
		if t.fset.Position(f.Pos()).Filename == builtinsFile {
			continue
		}
		for _, g := range f.Comments {
			if t.used[g] {
				continue
			}
			for _, c := range g.List {
				if _, ok := importLine(f, g, c); ok {
					continue
				}
				if strings.HasPrefix(c.Text, "//lean:import") {
					t.errorf(c.Pos(), "//lean:import is permitted only before the package clause")
				} else if _, _, ok := calleeLine(c); ok {
					t.errorf(c.Pos(), "//lean:callee is not directly before a call that go2lean makes a copy of the called function for: a call, not in the head of a loop, of a function of the same package that only calls the function literal that it gets, where the literal changes a variable around it. The line is //lean:callee with requires, ensures, invariant or decreases, and the last two need a function with one loop")
				} else if strings.HasPrefix(c.Text, "//lean:") {
					t.errorf(c.Pos(), "//lean: comment is not in the doc comment of a function or directly before a for loop or a label that starts one, or before a function literal that the code only calls by the one name of its variable")
				}
			}
		}
	}
}

// pascal makes a Lean module name from a Go package name: my_pkg → MyPkg.
func pascal(s string) string {
	var b strings.Builder
	up := true
	for _, r := range s {
		if r == '_' {
			up = true
			continue
		}
		if up {
			b.WriteString(strings.ToUpper(string(r)))
			up = false
		} else {
			b.WriteRune(r)
		}
	}
	return b.String()
}

// recvNamed gives the named type of the receiver of a method (T for a
// receiver of type T or *T), or nil.
func recvNamed(sig *types.Signature) *types.Named {
	if sig.Recv() == nil {
		return nil
	}
	rt := sig.Recv().Type()
	if p, ok := rt.(*types.Pointer); ok {
		rt = p.Elem()
	}
	named, _ := types.Unalias(rt).(*types.Named)
	return named
}
