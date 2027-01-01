/-
Fail if a theorem in the checked modules uses `sorry` or an axiom other than
the three standard axioms of Lean, or if a contract `F.spec` has no theorem
`F.correct` that states it. It also gives each declaration of the project to the
kernel again: a file can tell Lean to skip the kernel (`debug.skipKernelTC`).

Run: lake env lean --run CheckAxioms.lean [module or file…]

It also lists the models of the library that the proofs reach and that are not
exact: a havoc (an unknown value) or an assumption (one behaviour that Go
permits, or a bound), by the registry `internal/libstatus/status.tsv` (issue
#558). That report does not fail the check: a proof holds under these. A
library helper that no translation uses yet ("not yet") is listed apart. The
registry is read from `internal/libstatus/status.tsv` under the current
directory or its parent, or the file named by `--status FILE`. `--all-status`
lists every row (by default at most 25 of each kind).

A trusted contract (`//lean:trusted`) is an axiom `F.trusted` in a model.
`--generated MODULE` names a model that go2lean made in this run (`go2lean check`
names each one), and then the check permits `F.trusted` of these modules only.
Without it, a module is a model if its name ends in `_gen`.

An argument that ends in `.lean` is a file, relative to the project root: the
module of `examples/abs/abs_gen.lean` is `examples.abs.abs_gen`. Another
argument is a module name, such as `Go2Lean`. The script imports them and
checks the declarations of these modules and of their submodules. With no
argument, it checks the files that go2lean makes next to the Go code: each
`*_gen.lean` and `*_proofs.lean` under the current directory, but not in a
directory whose name starts with a dot or is `vendor` or `testdata`.
-/
import Lean
import Lean.Replay

open Lean

/-- The axioms that a proof can use. `bv_decide` and `native_decide` proofs add
native axioms; they are not in this list. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The module of a file: one name part for each part of its path, without `.lean`. -/
def moduleOfFile (path : System.FilePath) : Name :=
  let parts := (path.withExtension "").components.filter (fun c => c != "." && c != "")
  parts.foldl Name.mkStr .anonymous

/-- The files that go2lean makes, under dir. -/
partial def go2leanFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut out := #[]
  for e in ← dir.readDir do
    if e.fileName.startsWith "." || e.fileName == "vendor" || e.fileName == "testdata" then
      continue
    if ← e.path.isDir then
      out := out ++ (← go2leanFiles e.path)
    else if e.fileName.endsWith "_gen.lean" || e.fileName.endsWith "_proofs.lean" then
      out := out.push e.path
  return out

/-- A row of the registry of the models of the library. -/
structure StatusRow where
  key : String
  status : String
  fidelity : String
  /-- The module of the Lean file: `State.lean` is `Go2Lean.State`. -/
  module : Name
  symbol : String
  reason : String
  deriving Inhabited

/-- Read the registry: tab separated key, status, fidelity, `File.lean:symbol` and
reason; `#` starts a comment. A rejected row has no model and is left out. -/
def parseStatus (text : String) : Array StatusRow := Id.run do
  let mut rows := #[]
  for line in text.splitOn "\n" do
    if line.isEmpty || line.startsWith "#" then continue
    match line.splitOn "\t" with
    | [key, status, fidelity, model, reason] =>
      match model.splitOn ":" with
      | [file, symbol] =>
        let path : String := String.ofList ((if file.endsWith ".lean" then file.toList.take (file.length - 5) else file.toList))
        let module := (path.splitOn "/").foldl Name.mkStr `Go2Lean
        rows := rows.push { key, status, fidelity, module, symbol, reason }
      | _ => pure ()
    | _ => pure ()
  return rows

/-- The file of the registry: the argument of `--status`, or the file under the
current directory (the root of the repository) or its parent (`lean/`). -/
def findStatus (explicit : Option String) : IO (Option System.FilePath) := do
  match explicit with
  | some f => return some f
  | none =>
    for c in ["internal/libstatus/status.tsv", "../internal/libstatus/status.tsv"] do
      if ← System.FilePath.pathExists c then return some c
    return none

/-- Does the constant `n` of module `m` have the name of the symbol? The symbol
is the last part of the name, with the namespaces that the file opens before it
(`Go2Lean.Std.bufferGrowIO` for `bufferGrowIO`). -/
def isSymbol (n : Name) (symbol : String) : Bool :=
  let s := n.toString
  s == symbol || s.endsWith ("." ++ symbol)

/-- The constants that a constant uses, in the modules of the library and of the
generated code only: a constant of Lean itself cannot use a model. -/
def libraryUses (env : Environment) (ci : ConstantInfo) : Array Name :=
  (ci.type.getUsedConstants ++ (ci.value?.map (·.getUsedConstants)).getD #[]).filter fun c =>
    match env.getModuleIdxFor? c with
    | some i =>
      let root := (env.header.moduleNames[i.toNat]!).getRoot
      !(root == `Init || root == `Std || root == `Lean || root == `Lake)
    | none => true -- of the project

/-- The constants of the models in `watch` that the constant `n` reaches. -/
partial def reachModels (env : Environment) (watch : NameMap Nat) (n : Name) : Array Nat := Id.run do
  let mut seen : NameHashSet := {}
  let mut stack := #[n]
  let mut out : Array Nat := #[]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some i := watch.find? c then
      out := out.push i
    if let some ci := env.find? c then
      stack := stack ++ libraryUses env ci
  return out

/-- Does all that the constant `n` reaches use only the allowed axioms? `clean`
has constants that are known to. The result is `clean` with all that `n`
reaches, or none if `n` reaches another axiom or a name that is not in the
environment.

A constant is added to `clean` only when all that it reaches was walked and is
clean. So do not keep a part of a walk that fails, nor the cache of
`Lean.CollectAxioms`: an inductive type and its constructors use each other,
and in that cache one of them can lack the axioms of the other. -/
partial def onlyAllowed (env : Environment) (clean : NameHashSet) (n : Name) : Option NameHashSet := Id.run do
  let mut seen := clean
  let mut stack := #[n]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    match env.find? c with
    | none => return none
    | some ci =>
      if ci matches .axiomInfo _ then
        unless allowedAxioms.contains c do return none
      stack := stack ++ ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then
        stack := stack ++ v.getUsedConstants
      if let .inductInfo v := ci then
        stack := stack ++ v.ctors
  return some seen

/-- Why the constant `c` is not a proof of the contract `spec`, or none. A proof is
a theorem, and its statement is `spec`, up to unfolding: a constant with the name
only, or a definition with a `sorry`, proves nothing (issue #1300). -/
def notProof (env : Environment) (spec : ConstantInfo) (c : Name) : Option String :=
  match env.find? c with
  | none => some s!"{spec.name} has no proof {c}"
  | some (.thmInfo t) =>
    let levels := if spec.levelParams.isEmpty then [] else t.levelParams.map Level.param
    let want := mkConst spec.name levels
    if levels.length != spec.levelParams.length then
      some s!"{spec.name} has no proof: {c} has other universe levels"
    else if t.type.consumeMData == want then none
    else match Kernel.isDefEq env {} t.type want with
      | .ok true => none
      | _ => some s!"{spec.name} has no proof: {c} is a theorem with another statement"
  | some _ => some s!"{spec.name} has no proof: {c} is not a theorem"

/-- Is the module a part of Lean, of the library Go2Lean, or of another Lake
package that Lake fetched? These are trusted as they are built. The library is not
when it is what the script checks. -/
def isLibrary (sysroot : System.FilePath) (go2lean : Option System.FilePath) (roots : List Name)
    (m : Name) : IO Bool := do
  if roots.any (·.isPrefixOf m) then return false
  let under (dir : System.FilePath) (f : System.FilePath) : Bool :=
    f.normalize.toString.startsWith (dir.normalize.toString ++ System.FilePath.pathSeparator.toString)
  let f ← findOLean m
  if under sysroot f then return true
  if let some dir := go2lean then
    if m.getRoot == `Go2Lean && under dir f then return true
  return under ((← IO.currentDir) / ".lake" / "packages") f

/-- A module of the project: one that is not of a library. -/
structure ProjectModule where
  name : Name
  imports : Array Name
  constants : Array (Name × ConstantInfo)
  deriving Inhabited

/-- Read the compiled file of a module, with its private part if it has one. -/
def readModule (m : Name) : IO ProjectModule := do
  let file ← findOLean m
  unless ← file.pathExists do
    throw <| IO.userError s!"the module {m} is not built: there is no {file}"
  let mut files := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let f := level.adjustFileName file
    if ← f.pathExists then files := files.push f
  let parts ← readModuleDataParts files
  -- The last part has all the constants of the ones before it.
  let (some (first, _), some (last, _)) := (parts[0]?, parts.back?)
    | throw <| IO.userError s!"cannot read {file}"
  return { name := m, imports := first.imports.map (·.module), constants := last.constNames.zip last.constants }

/-- The modules of the project that the roots import, and the modules of the
libraries that these import. -/
def readProject (sysroot : System.FilePath) (roots : List Name) : IO (Array ProjectModule × Array Name) := do
  let go2lean ← try pure (← findOLean `Go2Lean).parent catch _ => pure none
  let mut seen : NameHashSet := {}
  let mut project := #[]
  let mut library := #[]
  let mut stack := roots.toArray
  while !stack.isEmpty do
    let m := stack.back!
    stack := stack.pop
    if seen.contains m then continue
    seen := seen.insert m
    if ← isLibrary sysroot go2lean roots m then
      library := library.push m
    else
      let pm ← readModule m
      project := project.push pm
      stack := stack ++ pm.imports
  return (project, library)

/-- A name that two modules of the project have, or none. Only two theorems with one
statement can share a name, as when Lean imports both: Lean makes such theorems in
each module that needs them (`f.hcongr_2`). Without this rule, a file could define
the contract `F.spec` again, or an axiom with the name of a trusted contract. -/
def sameName (ms : Array ProjectModule) : Option (Name × Name × Name) := Id.run do
  let mut seen : Std.HashMap Name (Name × ConstantInfo) := {}
  for m in ms do
    for (n, ci) in m.constants do
      match seen[n]? with
      | none => seen := seen.insert n (m.name, ci)
      | some (other, old) =>
        unless ci matches .thmInfo _ && old matches .thmInfo _ && ci.type == old.type && ci.levelParams == old.levelParams do
          return some (n, other, m.name)
  return none

/-- The modules in groups: two modules are in one group if one imports the other,
directly or not. -/
def importGroups (ms : Array ProjectModule) : Array (Array ProjectModule) := Id.run do
  let mut index : Std.HashMap Name Nat := {}
  for m in ms, i in [0:ms.size] do index := index.insert m.name i
  let mut next : Array (Array Nat) := Array.replicate ms.size #[]
  for m in ms, i in [0:ms.size] do
    for d in m.imports do
      if let some j := index[d]? then
        next := next.modify i (·.push j)
        next := next.modify j (·.push i)
  let mut seen : Std.HashSet Nat := {}
  let mut out := #[]
  for i in [0:ms.size] do
    if seen.contains i then continue
    let mut group := #[]
    let mut stack := #[i]
    while !stack.isEmpty do
      let x := stack.back!
      stack := stack.pop
      if seen.contains x then continue
      seen := seen.insert x
      group := group.push ms[x]!
      stack := stack ++ next[x]!
    out := out.push group
  return out

/-- A group of modules, and the environment that the kernel made of it: the
libraries and the declarations of the group, each of which the kernel checked. It
is the error of the kernel if it rejects one. -/
structure Group where
  modules : Array ProjectModule
  env : Except String Environment

/-- Give each declaration of the project to the kernel, on top of the libraries. A
file can add a declaration that the kernel did not check, and an import does not
check it (issue #1300). So the script does not import the modules of the project:
all that it looks at is what the kernel accepted here. Groups are checked at the
same time. If two modules have one theorem (sameName), a group has one of them, and
the kernel checks that one. -/
def replayProject (base : Environment) (groups : Array (Array ProjectModule)) : IO (Array Group) := do
  let kernelEnv := base.toKernelEnv
  let tasks ← groups.mapM fun ms => IO.asTask do
    let mut new : Std.HashMap Name ConstantInfo := {}
    for m in ms do
      for (n, ci) in m.constants do new := new.insertIfNew n ci
    return Environment.ofKernelEnv (← kernelEnv.replay new)
  return (groups.zip tasks).map fun (ms, t) =>
    { modules := ms, env := match t.get with | .ok e => .ok e | .error e => .error e.toString }

def main (args : List String) : IO UInt32 := do
  let mut statusFile : Option String := none
  let mut allStatus := false
  let mut generated : List Name := []
  let mut rest : List String := []
  let mut it := args
  while !it.isEmpty do
    match it with
    | "--status" :: f :: tl => statusFile := some f; it := tl
    | "--all-status" :: tl => allStatus := true; it := tl
    | "--generated" :: m :: tl => generated := m.toName :: generated; it := tl
    | a :: tl => rest := rest ++ [a]; it := tl
    | [] => pure ()
  let args := rest
  let roots ← if args.isEmpty then
      pure ((← go2leanFiles ".").toList.map moduleOfFile)
    else
      pure (args.map fun a => if a.endsWith ".lean" then moduleOfFile a else a.toName)
  if roots.isEmpty then
    IO.eprintln "no modules to check"
    return 1
  let sysroot ← findSysroot
  initSearchPath sysroot
  let (project, library) ← readProject sysroot roots
  if let some (n, a, b) := sameName project then
    IO.eprintln s!"two modules of the project have the name {n}: {a} and {b}"
    return 1
  let base ← if library.isEmpty then mkEmptyEnvironment
    else importModules (library.map fun m => { module := m }) {} (trustLevel := 1024)
  let groups ← replayProject base (importGroups project)
  let mut moduleOf : NameMap Name := {}
  -- The names that two groups have: what they use can differ.
  let mut shared : NameSet := {}
  for m in project do
    for (n, _) in m.constants do
      if moduleOf.contains n then shared := shared.insert n
      else moduleOf := moduleOf.insert n m.name
  -- An axiom F.trusted is a trusted contract if go2lean made it: a module that
  -- a person wrote can use the name too, and its own name can end in _gen.
  let isTrusted : Name → Bool := fun a =>
    a.isStr && a.getString! == "trusted" &&
      match moduleOf.find? a with
      | some m => if generated.isEmpty then m.isStr && m.getString!.endsWith "_gen" else generated.contains m
      | none => false
  -- The models of the library that the proofs reach (issue #558).
  let status ← findStatus statusFile
  let rows ← match status with
    | none => pure #[]
    | some f => pure (parseStatus (← IO.FS.readFile f))
  let mut watch : NameMap Nat := {}
  unless rows.isEmpty do
    let inexact (m : Name) : Array Nat :=
      (Array.range rows.size).filter fun i => rows[i]!.module == m && rows[i]!.fidelity != "exact"
    let find (watch : NameMap Nat) (candidates : Array Nat) (n : Name) (ci : ConstantInfo) : NameMap Nat :=
      if n.isInternalDetail || ci.isUnsafe then watch
      else candidates.foldl (fun w i => if isSymbol n rows[i]!.symbol then w.insert n i else w) watch
    -- The rows of each module, by its index: only these can match a constant
    -- of the module, and most modules have none.
    let rowsOf := base.header.moduleNames.map inexact
    for (n, ci) in base.constants.toList do
      if let some mi := base.getModuleIdxFor? n then
        let candidates := rowsOf[mi.toNat]!
        unless candidates.isEmpty do watch := find watch candidates n ci
    for m in project do
      let candidates := inexact m.name
      unless candidates.isEmpty do
        for (n, ci) in m.constants do watch := find watch candidates n ci
  let mut theoremsOf : Array Nat := Array.replicate rows.size 0
  let mut theorems : NameSet := {}
  let mut contracts := 0
  let mut bad := 0
  let mut unproved := 0
  let mut rejected := 0
  let mut trusted : Array Name := #[]
  let mut clean : NameHashSet := {}
  for g in groups do
    -- A declaration is checked if its module is one of the roots or a submodule.
    let constants := (g.modules.filter fun m => roots.any (·.isPrefixOf m.name)).flatMap (·.constants)
    let specs := constants.filterMap fun (n, ci) =>
      if ci matches .defnInfo _ && n.isStr && n.getString! == "spec" then some ci else none
    contracts := contracts + specs.size
    -- Lean makes theorems of its own, with internal names. But the proof of a
    -- contract counts with any name: that of a function _f is internal too.
    let proofs : NameHashSet := specs.foldl (fun s ci => s.insert (ci.name.getPrefix ++ `correct)) {}
    let mut thms : NameSet := {}
    for (n, ci) in constants do
      if ci matches .thmInfo _ && (!n.isInternalDetail || proofs.contains n) then thms := thms.insert n
    let new := thms.toArray.filter fun n => !theorems.contains n
    for n in new do theorems := theorems.insert n
    match g.env with
    | .error why =>
      IO.eprintln s!"the kernel of Lean rejects a declaration of the project: {why}"
      rejected := rejected + 1
      unproved := unproved + specs.size
    | .ok env =>
      for n in thms do
        if let some c := onlyAllowed env clean n then
          clean := shared.foldl (·.erase ·) c
          continue
        let axs ← (collectAxioms n : CoreM (Array Name)).toIO'
          { fileName := "CheckAxioms", fileMap := default } { env }
        -- A trusted contract (//lean:trusted) is an axiom F.trusted. It is
        -- permitted, and listed below.
        for a in axs do
          if isTrusted a && !trusted.contains a then
            trusted := trusted.push a
        let extra := axs.filter fun a => !allowedAxioms.contains a && !isTrusted a
        unless extra.isEmpty do
          IO.eprintln s!"{n} uses {extra.toList}"
          bad := bad + 1
      -- Each generated contract F.spec needs a proof F.correct.
      for spec in specs do
        let f := spec.name.getPrefix
        -- A trusted contract has the axiom F.trusted instead of a proof.
        if env.contains (f ++ `trusted) && isTrusted (f ++ `trusted) then continue
        if let some why := notProof env spec (f ++ `correct) then
          IO.eprintln why
          unproved := unproved + 1
      for n in new do
        for i in (reachModels env watch n).toList.eraseDups do
          theoremsOf := theoremsOf.modify i (· + 1)
  IO.println s!"checked {theorems.size} theorems, {bad} with sorry or other axioms"
  if status.isNone then
    IO.println "no internal/libstatus/status.tsv: the models that the proofs reach are not listed"
  -- One row can have several constants (a type and its helpers): count the
  -- theorems that reach any of them once.
  let report (title : String) (pick : StatusRow → Bool) : IO Unit := do
    let hit := (List.range rows.size).filter fun i => theoremsOf[i]! > 0 && pick rows[i]!
    unless hit.isEmpty do
      IO.println s!"{title}: {hit.length}"
      let shown := if allStatus then hit else hit.take 25
      for i in shown do
        let r := rows[i]!
        IO.println s!"  {r.key} ({theoremsOf[i]!} theorems): {r.reason}"
      if shown.length < hit.length then
        IO.println s!"  and {hit.length - shown.length} more (--all-status lists them)"
  report "the proofs rest on these havoc models (the value is unknown)" fun r => r.fidelity == "havoc"
  report "the proofs rest on these assumptions about Go" fun r => r.fidelity == "assumption" && r.status != "not yet"
  report "the proofs use these library helpers that no translation dispatches to yet (not a supported call)" fun r => r.status == "not yet"
  unless trusted.isEmpty do
    IO.println s!"the proofs trust these contracts (//lean:trusted): {trusted.toList}"
  IO.println s!"checked {contracts} contracts, {unproved} without a proof"
  return if bad == 0 && unproved == 0 && rejected == 0 then 0 else 1
