import Lean
import Std.Data.HashMap
/-
The model of concurrent Go programs: a state machine, as in TLA+.

A Go program with goroutines becomes a `Sys`: one small program (a list of
`Instr`) for each Go function that runs as a goroutine. A state has each
goroutine's program counter and variables, the channels, the wait groups, the
mutexes and the shared memory (the cells). One step of the system is one instruction of one goroutine,
so the steps of the goroutines interleave in each possible order. A send on
an unbuffered channel and the receive that takes the value are one step.

`check` computes the set of reachable states and checks that it is closed
under steps, that the initial state is in it, and that no state in it is
deadlocked or panicked or has a data race. `check_sound` proves that then no
reachable state is one of these. So a proof that a program is deadlock-free
is `check_sound sys fuel (by decide)`: the Lean kernel computes the check.

A variable that two goroutines can use is a cell of the state, and a read or
a write of it is one step. A data race is a state where two goroutines are
each at an instruction that uses the same cell, at least one of the two
writes it, and they are not both atomic operations (`cellRaced`). An `Add` of a
`WaitGroup` that can be the first one, from the counter 0, is in a race with a
`Wait` in the same way (`wgRaced`): Go can panic there, or its race detector
reports the two. The search for a race has more steps than the program: see
`hiddenSteps`.

Values are integers, and lists of values, in this model. The arithmetic of a
program wraps at the size of its type, as in Go (`Expr.wrap`); the arithmetic
of a `//lean:always` condition does not (`SExpr`). A struct and an
array are the list of their fields or elements, a slice is the list of its
elements, and a map is the list of its entries `[key, value]` in the order
of the keys. A string is an integer: the translator gives a number to each
string constant of the program.
-/

namespace Go2Lean.Conc

/-- A value: an integer, or a list of values (a struct, an array, a slice,
a map). A list is `nil`, or `cons` of its first element and the rest. -/
inductive Val where
  | int (n : Int)
  | nil
  | cons (head tail : Val)
  deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

/-- The integer of a value; a list has none, and gives 0. -/
def Val.toInt : Val → Int
  | .int n => n
  | _ => 0

/-- The elements of a list; an integer has none. The zero value of a slice
variable before its declaration is the integer 0, and is the empty slice. -/
def Val.items : Val → List Val
  | .cons h t => h :: t.items
  | _ => []

/-- The list with these elements. -/
def Val.list : List Val → Val
  | [] => .nil
  | v :: vs => .cons v (Val.list vs)

/-- The key of an entry of a map. -/
def Val.key (e : Val) : Val := e.items.getD 0 (.int 0)

/-- `m[k]`, or `d` (the zero value) if the map has no entry for `k`. -/
def getEntry (m : List Val) (k d : Val) : Val :=
  match m.find? (fun e => e.key == k) with
  | some e => e.items.getD 1 d
  | none => d

/-- `m[k] = v`. The entries stay in the order of their keys, so two maps
with the same entries are the same value. -/
def setEntry : List Val → Val → Val → List Val
  | [], k, v => [.list [k, v]]
  | e :: rest, k, v =>
    if e.key = k then .list [k, v] :: rest
    else if k.toInt < e.key.toInt then .list [k, v] :: e :: rest
    else e :: setEntry rest k v

/-- An expression over the variables of a goroutine. A condition is an
integer: 0 is false. -/
inductive Expr where
  | lit (n : Int)
  | var (i : Nat)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | lt (a b : Expr)
  | le (a b : Expr)
  | eq (a b : Expr)
  | not (a : Expr)
  /-- The integer `a` in a type with this number of bits, as Go wraps it. -/
  | wrap (bits : Nat) (signed : Bool) (a : Expr)
  /-- The empty list. -/
  | nil
  /-- The list `a` with `v` at its end: `append(a, v)`. -/
  | snoc (a v : Expr)
  /-- `len(a)`. -/
  | len (a : Expr)
  /-- `a[i]`, or 0 if `a` has no element `i`: the translator puts a check
  of the index, which panics, before each use. -/
  | index (a i : Expr)
  /-- The list `a` with `v` as its element `i`. -/
  | update (a i v : Expr)
  /-- `a[lo:hi]`. -/
  | slice (a lo hi : Expr)
  /-- `m[k]`, or `d` if the map `m` has no entry for `k`. -/
  | mapGet (m k d : Expr)
  /-- 1 if the map `m` has an entry for `k`. -/
  | mapHas (m k : Expr)
  /-- The map `m` with `m[k] = v`. -/
  | mapSet (m k v : Expr)
  /-- The map `m` after `delete(m, k)`. -/
  | mapDel (m k : Expr)
  deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

/-- The integer of a type with this number of bits that is equal to `x`
modulo `2 ^ bits`. -/
def wrapInt (bits : Nat) (signed : Bool) (x : Int) : Int :=
  let r := x % (2 ^ bits : Nat)
  if signed && ((2 ^ (bits - 1) : Nat) : Int) ≤ r then r - (2 ^ bits : Nat) else r

def Expr.eval (locals : List Val) : Expr → Val
  | .lit n => .int n
  | .var i => locals.getD i (.int 0)
  | .add a b => .int ((a.eval locals).toInt + (b.eval locals).toInt)
  | .sub a b => .int ((a.eval locals).toInt - (b.eval locals).toInt)
  | .mul a b => .int ((a.eval locals).toInt * (b.eval locals).toInt)
  | .lt a b => .int (if (a.eval locals).toInt < (b.eval locals).toInt then 1 else 0)
  | .le a b => .int (if (a.eval locals).toInt ≤ (b.eval locals).toInt then 1 else 0)
  | .eq a b => .int (if a.eval locals = b.eval locals then 1 else 0)
  | .not a => .int (if (a.eval locals).toInt = 0 then 1 else 0)
  | .wrap bits signed a => .int (wrapInt bits signed (a.eval locals).toInt)
  | .nil => .nil
  | .snoc a v => .list ((a.eval locals).items ++ [v.eval locals])
  | .len a => .int (a.eval locals).items.length
  | .index a i => (a.eval locals).items.getD (i.eval locals).toInt.toNat (.int 0)
  | .update a i v => .list ((a.eval locals).items.set (i.eval locals).toInt.toNat (v.eval locals))
  | .slice a lo hi =>
    .list (((a.eval locals).items.take (hi.eval locals).toInt.toNat).drop (lo.eval locals).toInt.toNat)
  | .mapGet m k d => getEntry (m.eval locals).items (k.eval locals) (d.eval locals)
  | .mapHas m k => .int (if (m.eval locals).items.any (fun e => e.key == k.eval locals) then 1 else 0)
  | .mapSet m k v => .list (setEntry (m.eval locals).items (k.eval locals) (v.eval locals))
  | .mapDel m k =>
    -- delete of a nil map (the integer 0) does nothing, and the map is nil after it
    match m.eval locals with
    | .int n => .int n
    | v => .list (v.items.filter (fun e => e.key != k.eval locals))

/-- The integer of an expression: a condition, a handle, an address. -/
def Expr.int (locals : List Val) (e : Expr) : Int := (e.eval locals).toInt

/-- A case of a `select`: a send or a receive, and the instruction to go to
when the case runs. -/
inductive SelCase where
  | send (ch : Expr) (v : Expr) (target : Nat)
  /-- Receive into `dst`; `ok` gets 1, or 0 if the channel is closed and empty. -/
  | recv (ch : Expr) (dst : Nat) (ok : Nat) (target : Nat)
  deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

/-- One instruction. A channel, a wait group or a mutex is an integer: its
index in the state. A nil channel is a negative integer: a send or a receive
on it waits forever, and a close of it panics, as in Go. -/
inductive Instr where
  | assign (dst : Nat) (e : Expr)
  | jmp (target : Nat)
  /-- Jump if the condition is 0 (false). -/
  | jz (cond : Expr) (target : Nat)
  | makeChan (dst : Nat) (cap : Nat)
  | send (ch : Expr) (v : Expr)
  /-- Receive into `dst`; `ok` gets 1, or 0 if the channel is closed and empty. -/
  | recv (ch : Expr) (dst : Nat) (ok : Nat)
  | close (ch : Expr)
  /-- `select`: one of the cases that can run, or `dflt` (the `default`
  case) if there is one and no case can run. -/
  | select (cases : List SelCase) (dflt : Option Nat)
  | makeWG (dst : Nat)
  | wgAdd (wg : Expr) (n : Expr)
  | wgWait (wg : Expr)
  | makeMutex (dst : Nat)
  | lock (mu : Expr)
  | unlock (mu : Expr)
  | makeRWMutex (dst : Nat)
  | rwLock (mu : Expr)
  | rwUnlock (mu : Expr)
  | rlock (mu : Expr)
  | runlock (mu : Expr)
  /-- `go f(args)`: start a goroutine that runs function `fn`. -/
  | spawn (fid : Nat) (args : List Expr)
  /-- `panic(v)`: the program panics. -/
  | panic
  /-- Make new cells of shared memory, one for each value. `dst` gets the
  address of the first one. An address is 1 or more: 0 is the nil pointer. -/
  | alloc (dst : Nat) (inits : List Expr)
  /-- Read the cell at `addr` into `dst`. `atomic` is true for an operation
  of `sync/atomic`. A read of the nil pointer panics. -/
  | load (dst : Nat) (addr : Expr) (atomic : Bool)
  /-- Write `v` to the cell at `addr`. A write to the nil pointer panics. -/
  | store (addr : Expr) (v : Expr) (atomic : Bool)
  /-- `atomic.AddInt64(addr, d)`: add `d` to the cell, an integer of this
  number of bits; `dst` gets the new value. -/
  | atomicAdd (dst : Nat) (addr : Expr) (d : Expr) (bits : Nat)
  /-- `atomic.CompareAndSwapInt64(addr, old, new)`: `dst` gets 1 if the cell
  was `old` and is now `new`, and 0 if not. -/
  | cas (dst : Nat) (addr : Expr) (old new : Expr)
  /-- `atomic.SwapInt64(addr, v)`: write `v`; `dst` gets the value before. -/
  | swap (dst : Nat) (addr : Expr) (v : Expr)
  /-- `dsts = f(args)`: call function `fid`. A local step. -/
  | call (fid : Nat) (args : List Expr) (dsts : List Nat)
  /-- `context.WithCancel(parent)`: `dst` gets the new context (see `Ctx`). A
  nil parent panics. -/
  | makeCtx (dst : Nat) (parent : Expr)
  /-- A call of the `CancelFunc` of the context `c`. More than one step: see
  `cancelNext`. A call of a nil `CancelFunc` panics. -/
  | cancel (c : Expr)
  /-- `ctx.Err()`: `dst` gets 1, `context.Canceled`, or 0, nil. -/
  | ctxErr (dst : Nat) (c : Expr)
  /-- `return vals`: go back to the caller. In the first function of a
  goroutine, the goroutine is at its end. A local step. -/
  | ret (vals : List Expr)
  | halt
  deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

/-- A function: its instructions, the number of its variables, and the Go
position of each instruction (for traces). -/
structure Func where
  name : String
  code : List Instr
  nlocals : Nat
  pos : List String
  deriving Repr, DecidableEq, Inhabited

/-- A system: the functions, and the one that starts (main). -/
structure Sys where
  funcs : List Func
  main : Nat
  deriving Repr, Inhabited

/-- A caller that waits for a call to return: where it continues, its
variables, and the variables that get the results. -/
structure Frame where
  fid : Nat
  pc : Nat
  locals : List Val
  dsts : List Nat
  deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

/-- A goroutine: the function that runs now, and its callers (the last one
is the function that the goroutine started with). -/
structure Proc where
  fid : Nat
  pc : Nat
  locals : List Val
  stack : List Frame := []
  /-- The goroutine is at an `Add` of a `WaitGroup` that could have run when
  the counter was 0: another `Add` ran first (see `markFirst` and `wgRaced`). -/
  first : Bool := false
  deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

structure Chan where
  cap : Nat
  buf : List Val
  closed : Bool
  deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

/-- A writer first closes the lock to new readers, then waits for the
readers admitted before it. Other writers wait outside that gate. -/
inductive RWWriter where
  | idle
  | waiting (goroutine : Nat)
  | held
  deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

structure RWMutex where
  writer : RWWriter := .idle
  readers : Nat := 0
  waitingReaders : List Nat := []
  /-- Readers woken by Unlock count as readers before RLock returns. -/
  grantedReaders : List Nat := []
  deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

/-- A context of `context.WithCancel`. The value of a `context.Context` is an
integer: 0 is nil, -1 is `context.Background()`, -2 is `context.TODO()`, and
`h + 1` is the context whose `Done` channel is the channel `h`. The context is
cancelled when that channel is closed: Go sets the error and closes the channel
under one lock. A `CancelFunc` has the value of its context. -/
structure Ctx where
  /-- The `Done` channel. -/
  chan : Nat
  /-- The value of the parent. -/
  parent : Int
  deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

structure St where
  procs : List Proc
  chans : List Chan
  wgs : List Int
  mutexes : List Bool
  rwMutexes : List RWMutex := []
  /-- The shared memory: the cell at the address `a` is `cells[a - 1]`. -/
  cells : List Val := []
  ctxs : List Ctx := []
  panicked : Bool
  deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

def instrOf (sys : Sys) (p : Proc) : Instr :=
  ((sys.funcs.getD p.fid default).code).getD p.pc .halt

def setLocal (p : Proc) (i : Nat) (v : Val) : Proc :=
  { p with locals := p.locals.set i v }

/-- Give the results `vs` of a call to the variables `dsts` of the caller. -/
def setLocals (locals : List Val) : List Nat → List Val → List Val
  | d :: ds, v :: vs => setLocals (locals.set d v) ds vs
  | _, _ => locals

/-- Run the local instructions (assign, jmp, jz, call, ret) of a goroutine, up to its
next instruction that another goroutine can see. A local step changes only
the goroutine's own variables, so it does not change what the other
goroutines can do: the steps of the system are the visible instructions.
This makes the state space much smaller. `fuel` bounds a loop with no
visible instruction. -/
def runLocal (sys : Sys) : Nat → Proc → Proc
  | 0, p => p
  | fuel + 1, p =>
    match ((sys.funcs.getD p.fid default).code).getD p.pc .halt with
    | .assign dst e => runLocal sys fuel { p with pc := p.pc + 1, locals := p.locals.set dst (e.eval p.locals) }
    | .jmp t => runLocal sys fuel { p with pc := t }
    | .jz c t => runLocal sys fuel (if c.int p.locals = 0 then { p with pc := t } else { p with pc := p.pc + 1 })
    | .call fid args dsts =>
      let f := sys.funcs.getD fid default
      runLocal sys fuel
        { fid := fid, pc := 0,
          locals := args.map (·.eval p.locals) ++ List.replicate (f.nlocals - args.length) (.int 0),
          stack := { fid := p.fid, pc := p.pc + 1, locals := p.locals, dsts := dsts } :: p.stack }
    | .ret vals =>
      match p.stack with
      -- The end of the goroutine: after the last instruction, which is `halt`.
      | [] => { p with pc := (sys.funcs.getD p.fid default).code.length }
      | fr :: rest =>
        runLocal sys fuel
          { fid := fr.fid, pc := fr.pc,
            locals := setLocals fr.locals fr.dsts (vals.map (·.eval p.locals)), stack := rest }
    | _ => p

def localFuel : Nat := 10000

def mainProc (sys : Sys) : Proc :=
  let f := sys.funcs.getD sys.main default
  runLocal sys localFuel { fid := sys.main, pc := 0, locals := List.replicate f.nlocals (.int 0) }

def initial (sys : Sys) : St :=
  { procs := [mainProc sys], chans := [], wgs := [], mutexes := [], panicked := false }


def setProc (s : St) (i : Nat) (p : Proc) : St := { s with procs := s.procs.set i p }

/-- The next instruction, and then the local instructions after it. -/
def advanceIn (sys : Sys) (p : Proc) : Proc := runLocal sys localFuel { p with pc := p.pc + 1 }

/-- The instruction `t`, and then the local instructions after it. -/
def goto (sys : Sys) (p : Proc) (t : Nat) : Proc := runLocal sys localFuel { p with pc := t }

def idx (v : Int) : Nat := v.toNat

/-- The value of the cell at the address `a`. -/
def cellAt (s : St) (a : Int) : Val := s.cells.getD (idx (a - 1)) (.int 0)

/-- The state with `v` in the cell at the address `a`. -/
def setCell (s : St) (a : Int) (v : Val) : St := { s with cells := s.cells.set (idx (a - 1)) v }

/-- The states after goroutine `i` sends `v` on the channel `h` and goes to
`t`, other than a send on an unbuffered channel, which `rendezvous` makes. -/
def sendSteps (sys : Sys) (s : St) (i : Nat) (p : Proc) (h : Int) (v : Val) (t : Nat) : List St :=
  let c := s.chans.getD (idx h) default
  if h < 0 then []  -- a nil channel
  else if c.closed then [{ s with panicked := true }]
  else if c.cap = 0 then []  -- a rendezvous: see `rendezvous`
  else if c.buf.length < c.cap then
    let s' := { s with chans := s.chans.set (idx h) { c with buf := c.buf ++ [v] } }
    [setProc s' i (goto sys p t)]
  else []

/-- The states after goroutine `i` receives from the channel `h` and goes to
`t`, other than the step of a receiver on an unbuffered channel, which
`rendezvous` makes. -/
def recvSteps (sys : Sys) (s : St) (i : Nat) (p : Proc) (h : Int) (dst ok t : Nat) : List St :=
  let c := s.chans.getD (idx h) default
  if h < 0 then [] else  -- a nil channel
  match c.buf with
  | v :: rest =>
    let s' := { s with chans := s.chans.set (idx h) { c with buf := rest } }
    [setProc s' i (goto sys (setLocal (setLocal p dst v) ok (.int 1)) t)]
  | [] => if c.closed then [setProc s i (goto sys (setLocal (setLocal p dst (.int 0)) ok (.int 0)) t)] else []

/-- The context `c` is cancelled. `Background` and `TODO` never are. -/
def ctxDone (s : St) (c : Int) : Bool :=
  decide (0 < c) && (s.chans.getD (idx (c - 1)) default).closed

/-- The context `c` is `root` or below it. `fuel` bounds the way up. -/
def ctxBelow (ctxs : List Ctx) (root : Int) : Nat → Int → Bool
  | 0, _ => false
  | fuel + 1, c =>
    c == root || (decide (0 < c) &&
      match ctxs.find? (fun x => x.chan == idx (c - 1)) with
      | some x => ctxBelow ctxs root fuel x.parent
      | none => false)

/-- Cancel the context with the `Done` channel `h`. -/
def cancelOne (s : St) (h : Nat) : St :=
  { s with chans := s.chans.set h { s.chans.getD h default with closed := true } }

/-- The states after the next step of a call of the `CancelFunc` of `c`. Go
cancels `c`, and then each context below it, a parent before its children and
the children of one parent in any order. Another goroutine can run between two
of them: it can see a context that is cancelled and a child that is not. The
list is empty if nothing is left to cancel.

In Go a second call waits for the first one, and a call for a child waits for
a call for its parent. Here each of them can go on earlier: the model has more
schedules than Go, and never fewer. -/
def cancelNext (s : St) (c : Int) : List St :=
  if !ctxDone s c then [cancelOne s (idx (c - 1))]
  else
    (s.ctxs.filter fun x =>
      !ctxDone s (x.chan + 1) && ctxDone s x.parent &&
        ctxBelow s.ctxs c (s.ctxs.length + 1) (x.chan + 1)).map fun x => cancelOne s x.chan

/-- An `Add` makes the counter of the `WaitGroup` `w` leave 0. Each other
goroutine that is at an `Add` of `w` with a positive number could have been the
first one, so it gets the mark `first`, until its `Add` runs. The counter alone
does not show this: it is not 0 from now on. -/
def markFirst (sys : Sys) (s : St) (w : Nat) : St :=
  { s with procs := s.procs.map fun q =>
    match instrOf sys q with
    | .wgAdd wg n =>
      if idx (wg.int q.locals) == w && decide (0 < n.int q.locals) then { q with first := true } else q
    | _ => q }

/-- The states after one step of goroutine `i`, other than a send and a
receive on an unbuffered channel as one step, which `rendezvous` makes. -/
def stepProc (sys : Sys) (s : St) (i : Nat) (p : Proc) : List St :=
  let val := fun (e : Expr) => e.eval p.locals
  let ev := fun (e : Expr) => e.int p.locals
  match instrOf sys p with
  | .halt => []
  | .assign _ _ => [setProc s i (runLocal sys localFuel p)]
  | .jmp t => [setProc s i (runLocal sys localFuel { p with pc := t })]
  | .jz _ _ => [setProc s i (runLocal sys localFuel p)]
  | .call _ _ _ => [setProc s i (runLocal sys localFuel p)]
  | .ret _ => [setProc s i (runLocal sys localFuel p)]
  | .makeChan dst cap =>
    let s' := { s with chans := s.chans ++ [{ cap := cap, buf := [], closed := false }] }
    [setProc s' i (advanceIn sys (setLocal p dst (.int s.chans.length)))]
  | .send ch v => sendSteps sys s i p (ev ch) (val v) (p.pc + 1)
  | .recv ch dst ok => recvSteps sys s i p (ev ch) dst ok (p.pc + 1)
  | .select cases dflt =>
    -- The cases that can run with the channels as they are now. A case on an
    -- unbuffered channel runs with another goroutine: see `rendezvous`.
    let ready := cases.flatMap fun c =>
      match c with
      | .send ch v t => sendSteps sys s i p (ev ch) (val v) t
      | .recv ch dst ok t => recvSteps sys s i p (ev ch) dst ok t
    -- The default case runs if no case can run now. A goroutine that is at
    -- a send or a receive on an unbuffered channel of a case does not stop
    -- the default case: in Go it may not be there yet.
    match dflt with
    | some t => if ready.isEmpty then [setProc s i (goto sys p t)] else ready
    | none => ready
  | .close ch =>
    let c := s.chans.getD (idx (ev ch)) default
    if ev ch < 0 || c.closed then [{ s with panicked := true }]
    else [setProc { s with chans := s.chans.set (idx (ev ch)) { c with closed := true } } i (advanceIn sys p)]
  | .makeWG dst =>
    [setProc { s with wgs := s.wgs ++ [0] } i (advanceIn sys (setLocal p dst (.int s.wgs.length)))]
  | .wgAdd wg n =>
    -- Go keeps the counter in an `int32`: a counter past it is negative.
    let old := s.wgs.getD (idx (ev wg)) 0
    let v := old + ev n
    if v < 0 || 2147483647 < v then [{ s with panicked := true }]
    else
      let s' := if old = 0 then markFirst sys s (idx (ev wg)) else s
      [setProc { s' with wgs := s.wgs.set (idx (ev wg)) v } i (advanceIn sys { p with first := false })]
  | .wgWait wg => if s.wgs.getD (idx (ev wg)) 0 = 0 then [setProc s i (advanceIn sys p)] else []
  | .makeMutex dst =>
    [setProc { s with mutexes := s.mutexes ++ [false] } i (advanceIn sys (setLocal p dst (.int s.mutexes.length)))]
  | .lock mu =>
    if s.mutexes.getD (idx (ev mu)) false then []
    else [setProc { s with mutexes := s.mutexes.set (idx (ev mu)) true } i (advanceIn sys p)]
  | .unlock mu =>
    if s.mutexes.getD (idx (ev mu)) false then
      [setProc { s with mutexes := s.mutexes.set (idx (ev mu)) false } i (advanceIn sys p)]
    else [{ s with panicked := true }]
  | .makeRWMutex dst =>
    [setProc { s with rwMutexes := s.rwMutexes ++ [default] } i
      (advanceIn sys (setLocal p dst (.int s.rwMutexes.length)))]
  | .rwLock mu =>
    let m := idx (ev mu)
    let rw := s.rwMutexes.getD m default
    match rw.writer with
    | .idle =>
      if rw.readers = 0 then
        [setProc { s with rwMutexes := s.rwMutexes.set m { rw with writer := .held } } i
          (advanceIn sys p)]
      else [{ s with rwMutexes := s.rwMutexes.set m { rw with writer := .waiting i } }]
    | .waiting j =>
      if i = j && rw.readers = 0 then
        [setProc { s with rwMutexes := s.rwMutexes.set m { rw with writer := .held } } i
          (advanceIn sys p)]
      else []
    | .held => []
  | .rwUnlock mu =>
    let m := idx (ev mu)
    let rw := s.rwMutexes.getD m default
    if rw.writer == .held then
      let rw' : RWMutex := {
        writer := .idle
        readers := rw.waitingReaders.length
        grantedReaders := rw.grantedReaders ++ rw.waitingReaders
      }
      [setProc { s with rwMutexes := s.rwMutexes.set m rw' } i (advanceIn sys p)]
    else [{ s with panicked := true }]
  | .rlock mu =>
    let m := idx (ev mu)
    let rw := s.rwMutexes.getD m default
    if rw.grantedReaders.contains i then
      let rw' := { rw with grantedReaders := rw.grantedReaders.erase i }
      [setProc { s with rwMutexes := s.rwMutexes.set m rw' } i (advanceIn sys p)]
    else if rw.writer == .idle then
      let rw' := { rw with readers := rw.readers + 1 }
      [setProc { s with rwMutexes := s.rwMutexes.set m rw' } i (advanceIn sys p)]
    else if rw.waitingReaders.contains i then []
    else
      let rw' := { rw with waitingReaders := rw.waitingReaders ++ [i] }
      [{ s with rwMutexes := s.rwMutexes.set m rw' }]
  | .runlock mu =>
    let m := idx (ev mu)
    let rw := s.rwMutexes.getD m default
    if rw.readers = 0 then [{ s with panicked := true }]
    else
      let rw' := { rw with readers := rw.readers - 1 }
      [setProc { s with rwMutexes := s.rwMutexes.set m rw' } i (advanceIn sys p)]
  | .panic => [{ s with panicked := true }]
  | .alloc dst inits =>
    [setProc { s with cells := s.cells ++ inits.map val } i
      (advanceIn sys (setLocal p dst (.int (s.cells.length + 1))))]
  | .load dst addr _ =>
    if ev addr ≤ 0 then [{ s with panicked := true }]
    else [setProc s i (advanceIn sys (setLocal p dst (cellAt s (ev addr))))]
  | .store addr v _ =>
    if ev addr ≤ 0 then [{ s with panicked := true }]
    else [setProc (setCell s (ev addr) (val v)) i (advanceIn sys p)]
  | .atomicAdd dst addr d bits =>
    if ev addr ≤ 0 then [{ s with panicked := true }]
    else
      let v := Val.int (wrapInt bits true ((cellAt s (ev addr)).toInt + ev d))
      [setProc (setCell s (ev addr) v) i (advanceIn sys (setLocal p dst v))]
  | .cas dst addr old new =>
    if ev addr ≤ 0 then [{ s with panicked := true }]
    else if cellAt s (ev addr) = val old then
      [setProc (setCell s (ev addr) (val new)) i (advanceIn sys (setLocal p dst (.int 1)))]
    else [setProc s i (advanceIn sys (setLocal p dst (.int 0)))]
  | .swap dst addr v =>
    if ev addr ≤ 0 then [{ s with panicked := true }]
    else [setProc (setCell s (ev addr) (val v)) i (advanceIn sys (setLocal p dst (cellAt s (ev addr))))]
  | .makeCtx dst parent =>
    if ev parent = 0 then [{ s with panicked := true }]
    else
      -- A child of a cancelled context starts cancelled.
      let h := s.chans.length
      let s' := { s with
        chans := s.chans ++ [{ cap := 0, buf := [], closed := ctxDone s (ev parent) }]
        ctxs := s.ctxs ++ [{ chan := h, parent := ev parent }] }
      [setProc s' i (advanceIn sys (setLocal p dst (.int (h + 1))))]
  | .cancel c =>
    if ev c = 0 then [{ s with panicked := true }]
    else
      match cancelNext s (ev c) with
      | [] => [setProc s i (advanceIn sys p)]
      -- The call returns with the last one: no goroutine can see a difference.
      | ts => ts.map fun t =>
        if (cancelNext t (ev c)).isEmpty then setProc t i (advanceIn sys p) else t
  | .ctxErr dst c =>
    if ev c = 0 then [{ s with panicked := true }]
    else [setProc s i (advanceIn sys (setLocal p dst (.int (if ctxDone s (ev c) then 1 else 0))))]
  | .spawn fid args =>
    let f := sys.funcs.getD fid default
    let locals := (args.map val) ++ List.replicate (f.nlocals - args.length) (.int 0)
    [setProc { s with procs := s.procs ++ [runLocal sys localFuel { fid := fid, pc := 0, locals := locals }] } i (advanceIn sys p)]

/-- The sends that a goroutine can do at its instruction: the channel, the
value, and the instruction after. A `select` has one for each send case. -/
def sendOffers (sys : Sys) (p : Proc) : List (Int × Val × Nat) :=
  match instrOf sys p with
  | .send ch v => [(ch.int p.locals, v.eval p.locals, p.pc + 1)]
  | .select cases _ => cases.filterMap fun c =>
    match c with
    | .send ch v t => some (ch.int p.locals, v.eval p.locals, t)
    | .recv _ _ _ _ => none
  | _ => []

/-- The receives that a goroutine can do at its instruction: the channel,
the variables for the value and for `ok`, and the instruction after. -/
def recvOffers (sys : Sys) (p : Proc) : List (Int × Nat × Nat × Nat) :=
  match instrOf sys p with
  | .recv ch dst ok => [(ch.int p.locals, dst, ok, p.pc + 1)]
  | .select cases _ => cases.filterMap fun c =>
    match c with
    | .recv ch dst ok t => some (ch.int p.locals, dst, ok, t)
    | .send _ _ _ => none
  | _ => []

/-- The steps where goroutine `i` sends on an unbuffered channel and
goroutine `j` receives the value, as one step. The send and the receive can
each be a case of a `select`. -/
def rendezvous (sys : Sys) (s : St) (i : Nat) (p : Proc) : List St :=
  (sendOffers sys p).flatMap fun (h, v, t) =>
    let c := s.chans.getD (idx h) default
    if h < 0 || c.cap ≠ 0 || c.closed then [] else
    (List.range s.procs.length).flatMap fun j =>
      if j = i then [] else
      let q := s.procs.getD j default
      (recvOffers sys q).filterMap fun (h', dst, ok, t') =>
        if h' = h then
          some (setProc (setProc s i (goto sys p t)) j (goto sys (setLocal (setLocal q dst v) ok (.int 1)) t'))
        else none

/-- The main goroutine (goroutine 0) is at its end. In Go the program then
ends, also if other goroutines are blocked: that is not a deadlock. -/
def mainDone (sys : Sys) (s : St) : Bool :=
  instrOf sys (s.procs.getD 0 default) == .halt

/-- All the states after one step. A panicked state has no steps. After the
end of main the other goroutines can still run: Go ends the program some time
after the last operation of main, and a goroutine can panic before that. -/
def successors (sys : Sys) (s : St) : List St :=
  if s.panicked then [] else
  (List.range s.procs.length).flatMap fun i =>
    let p := s.procs.getD i default
    stepProc sys s i p ++ rendezvous sys s i p

/-- No step is possible, and main is not at its end: Go reports "all
goroutines are asleep - deadlock!". -/
def deadlocked (sys : Sys) (s : St) : Bool :=
  !s.panicked && (successors sys s).isEmpty && !mainDone sys s

/-! ## Data races -/

/-- A use of a cell: its address, whether it is a write, and whether it is
an operation of `sync/atomic`. -/
abbrev Access := Int × Bool × Bool

/-- The cell that the next instruction of a goroutine uses, if it uses one. -/
def accessOf (sys : Sys) (p : Proc) : Option Access :=
  match instrOf sys p with
  | .load _ addr atomic => some (addr.int p.locals, false, atomic)
  | .store addr _ atomic => some (addr.int p.locals, true, atomic)
  | .atomicAdd _ addr _ _ => some (addr.int p.locals, true, true)
  | .cas _ addr _ _ => some (addr.int p.locals, true, true)
  | .swap _ addr _ => some (addr.int p.locals, true, true)
  | _ => none

/-- Two uses are a data race: the same cell, at least one is a write, and
they are not both atomic. -/
def conflict (a b : Access) : Bool :=
  a.1 == b.1 && decide (0 < a.1) && (a.2.1 || b.2.1) && !(a.2.2 && b.2.2)

def anyConflict : List Access → Bool
  | [] => false
  | a :: rest => rest.any (conflict a) || anyConflict rest

/-- The state has a data race: two goroutines are each at an instruction
that uses the same cell, in conflict. Each of the two can run next, in each
order, so no lock and no channel puts one before the other. In Go such a
program has no defined behaviour. -/
def cellRaced (sys : Sys) (s : St) : Bool :=
  anyConflict (s.procs.filterMap (accessOf sys))

/-- The goroutine is at an `Add` that can start a new use of a `WaitGroup`:
the counter is 0, and the `Add` does not make it negative, or the counter was 0
while the goroutine was at this `Add` (`Proc.first`). It gives the index of the
`WaitGroup`. -/
def wgStart (sys : Sys) (s : St) (p : Proc) : Option Nat :=
  match instrOf sys p with
  | .wgAdd wg n =>
    let w := idx (wg.int p.locals)
    if p.first || (s.wgs.getD w 0 = 0 && decide (0 ≤ n.int p.locals)) then some w else none
  | _ => none

/-- The goroutine is at a `Wait` of the `WaitGroup` with the index `w`. -/
def atWait (sys : Sys) (w : Nat) (p : Proc) : Bool :=
  match instrOf sys p with
  | .wgWait wg => idx (wg.int p.locals) == w
  | _ => false

/-- A goroutine is at an `Add` of a `WaitGroup` whose counter is 0, and
another one is at a `Wait` of it. In Go the `Add` must happen before the
`Wait`, or after the `Wait` has returned. A `Wait` that Go has released and
that has not returned is still at its `Wait` here, so each panic of
`WaitGroup` for a misuse ("WaitGroup is reused before previous Wait has
returned" and "Add called concurrently with Wait") has such a state before
it. An `Add(0)` counts too: Go panics if it runs while the last `Done`
releases the goroutines that wait.

The counter can also be more than 0 in the state, if the goroutine has the mark
`first`. In another schedule its `Add` runs before the `Add` that made the
counter positive, and the `Wait` comes later with no order between the two. Go
does not panic, but the first `Add` must be synchronized with the `Wait`, and
the race detector reports it (issue #952). Such a schedule always has such a
state next to it: the goroutine can stay at its `Add` while the others, which do
not depend on it, go on to the `Wait`. -/
def wgRaced (sys : Sys) (s : St) : Bool :=
  s.procs.any fun p =>
    match wgStart sys s p with
    | some w => s.procs.any (atWait sys w)
    | none => false

/-- The state has a data race on a cell, or an `Add` of a `WaitGroup` in a
race with a `Wait`. -/
def raced (sys : Sys) (s : St) : Bool :=
  cellRaced sys s || wgRaced sys s

/-- The `select` with these cases, of goroutine `i`, can take its `default`
case though a case can run with the channels as they are now: for the search
for a data race only (see `hiddenStep`). A closed channel stays closed, so its
case stops the `default` case. If each other goroutine is at its end, no
goroutine is left that could have filled or emptied the channel. -/
def hidesDefault (sys : Sys) (s : St) (i : Nat) (p : Proc) (cases : List SelCase) : Bool :=
  let chan := fun (e : Expr) =>
    if e.int p.locals < 0 then none else s.chans[idx (e.int p.locals)]?
  let closed := cases.any fun c =>
    match c with
    | .send ch _ _ | .recv ch _ _ _ => ((chan ch).map (·.closed)).getD false
  let ready := cases.any fun c =>
    match c with
    | .send ch _ _ => ((chan ch).map fun c => decide (c.buf.length < c.cap)).getD false
    | .recv ch _ _ _ => ((chan ch).map fun c => !c.buf.isEmpty).getD false
  ready && !closed &&
    (List.range s.procs.length).any fun j => j != i && instrOf sys (s.procs.getD j default) != .halt

/-- The step of goroutine `i` that only the search for a data race has (issue #941).

A `default` case that runs because a buffered channel is full (or empty) shows
that another goroutine has sent (or received). In Go this puts no order between
the two goroutines: a send or a receive that does not happen synchronizes
nothing. So in `go func() { x = 1; ch <- 1 }()` with
`select { case ch <- 2: default: use(x) }` the two uses of `x` are a data race,
and in the states of `Reachable` the write is always before the read.

Take a run with two conflicting uses that Go does not order, and keep only the
operations that Go orders before one of them. The search has to find that run
too. An operation that is not kept can be one that the run needs in the model:

- The send (or the receive) of another goroutine that filled (or emptied) the
  channel before a `default` case. So here the `default` case can run without it.
- The `Lock`, `RLock` or `Add` of another goroutine before an `Unlock`,
  `RUnlock` or `Done`: Go orders an `Unlock` before the next `Lock`, and not a
  `Lock` before its `Unlock`. So here an operation that has no `Lock` goes on,
  and is no panic. After an `Unlock` of an `RWMutex` no reader has the lock, also
  if the `RUnlock` of a reader is not kept: Go orders it only before the `Lock`
  that this `Unlock` ends. A counter of a `WaitGroup` does not go below 0.
- A `Done` of another goroutine before an `Add`: the counter can then be too
  large here, and that is no panic.

In a program with no panic, the last two can come only after such a `default`
case. The check rejects some programs with no race in Go: those with a `default`
case that never runs, or that can run in Go only later than the search lets it
run. -/
def hiddenStep (sys : Sys) (s : St) (i : Nat) (p : Proc) : List St :=
  let ev := fun (e : Expr) => idx (e.int p.locals)
  match instrOf sys p with
  | .select cases (some t) => if hidesDefault sys s i p cases then [setProc s i (goto sys p t)] else []
  | .unlock mu => if s.mutexes.getD (ev mu) false then [] else [setProc s i (advanceIn sys p)]
  | .rwUnlock mu =>
    if (s.rwMutexes.getD (ev mu) default).writer == .held then []
    else [setProc { s with rwMutexes := s.rwMutexes.set (ev mu) default } i (advanceIn sys p)]
  | .runlock mu =>
    if (s.rwMutexes.getD (ev mu) default).readers = 0 then [setProc s i (advanceIn sys p)] else []
  | .wgAdd wg n =>
    let v := s.wgs.getD (ev wg) 0 + n.int p.locals
    if v < 0 || 2147483647 < v then
      [setProc { s with wgs := s.wgs.set (ev wg) (max v 0) } i (advanceIn sys { p with first := false })]
    else []
  | _ => []

/-- The steps of `hiddenStep` for each goroutine. -/
def hiddenSteps (sys : Sys) (s : St) : List St :=
  if s.panicked then [] else
  (List.range s.procs.length).flatMap fun i =>
    hiddenStep sys s i (s.procs.getD i default)

/-- The states after one step, for the search for a data race. -/
def raceSuccessors (sys : Sys) (s : St) : List St :=
  successors sys s ++ hiddenSteps sys s

/-- The states that the search for a data race can reach: each state of
`Reachable`, and those after a step of `hiddenSteps`. A deadlock, a panic or a
false condition in one of the others says nothing about the program. -/
inductive RaceReachable (sys : Sys) : St → Prop where
  | init : RaceReachable sys (initial sys)
  | step {s t : St} : RaceReachable sys s → t ∈ raceSuccessors sys s → RaceReachable sys t

/-- The states that the system can reach. -/
inductive Reachable (sys : Sys) : St → Prop where
  | init : Reachable sys (initial sys)
  | step {s t : St} : Reachable sys s → t ∈ successors sys s → Reachable sys t

/-- A set of states: those that `step` reaches after at most `fuel` rounds. -/
def closureOf (step : St → List St) : Nat → List St → List St
  | 0, S => S
  | n + 1, S =>
    let next := (S.flatMap step).eraseDups.filter (fun t => !S.contains t)
    if next.isEmpty then S else closureOf step n (S ++ next)

/-- A set of states: the reachable states after at most `fuel` rounds. -/
def closure (sys : Sys) : Nat → List St → List St := closureOf (successors sys)

/-- The check: the set has the initial state, every step from a state in the
set goes to a state in the set, and no state in it is deadlocked or panicked
or has a data race. And the same for the data race with the steps of
`raceSuccessors`. -/
def check (sys : Sys) (fuel : Nat) : Bool :=
  let S := closure sys fuel [initial sys]
  let R := closureOf (raceSuccessors sys) fuel [initial sys]
  (S.contains (initial sys) &&
  S.all (fun s => (successors sys s).all (fun t => S.contains t)) &&
  S.all (fun s => !deadlocked sys s && !s.panicked && !raced sys s)) &&
  (R.contains (initial sys) &&
  R.all (fun s => (raceSuccessors sys s).all (fun t => R.contains t)) &&
  R.all (fun s => !raced sys s))

theorem reachable_mem {sys : Sys} {S : List St} (hinit : initial sys ∈ S)
    (hclosed : ∀ s ∈ S, ∀ t ∈ successors sys s, t ∈ S) :
    ∀ s, Reachable sys s → s ∈ S := by
  intro s h
  induction h with
  | init => exact hinit
  | step _ ht ih => exact hclosed _ ih _ ht

theorem raceReachable_mem {sys : Sys} {S : List St} (hinit : initial sys ∈ S)
    (hclosed : ∀ s ∈ S, ∀ t ∈ raceSuccessors sys s, t ∈ S) :
    ∀ s, RaceReachable sys s → s ∈ S := by
  intro s h
  induction h with
  | init => exact hinit
  | step _ ht ih => exact hclosed _ ih _ ht

/-- No reachable state is deadlocked or panicked or has a data race, and no
state of the search for a data race (`RaceReachable`) has one. -/
def Safe (sys : Sys) : Prop :=
  (∀ s, Reachable sys s →
    deadlocked sys s = false ∧ s.panicked = false ∧ raced sys s = false) ∧
  ∀ s, RaceReachable sys s → raced sys s = false

/-- If the check passes, no reachable state is deadlocked or panicked or has
a data race: the program cannot deadlock, it does not panic (send on a
closed channel, close of a closed channel, a negative WaitGroup counter,
unlock of an unlocked mutex, a use of a nil pointer), and it has no data
race and no `Add` of a WaitGroup in a race with a `Wait` (`raced`), also none
that a `default` case hides (`hiddenSteps`). -/
theorem check_sound (sys : Sys) (fuel : Nat) (h : check sys fuel = true) : Safe sys := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨hinit, hclosed⟩, hsafe⟩, ⟨hinitR, hclosedR⟩, hsafeR⟩ := h
  constructor
  · intro s hs
    have hm := reachable_mem hinit (fun s hs t ht => by simpa using hclosed s hs t ht) s hs
    have := hsafe s hm
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · intro s hs
    have hm := raceReachable_mem hinitR (fun s hs t ht => by simpa using hclosedR s hs t ht) s hs
    simpa using hsafeR s hm

/-! ## Invariants

A `//lean:always` comment gives a condition over the variables of the main
goroutine and the channels. `Always` says that it holds in each reachable
state. A state is a point where each goroutine is at an instruction that the
others can see (a channel, context, `WaitGroup` or mutex operation, a `select`, a `go`, a `panic`,
a read or a write of shared memory)
or at its end: the local steps between two such points are not states.
-/

/-- An expression over a state: the variables of the main goroutine
(goroutine 0), the length and the capacity of a channel, and the value of a
cell of shared memory. A condition is an integer: 0 is false. -/
inductive SExpr where
  | lit (n : Int)
  | var (i : Nat)
  | chanLen (ch : SExpr)
  | chanCap (ch : SExpr)
  | cell (addr : SExpr)
  | add (a b : SExpr)
  | sub (a b : SExpr)
  | mul (a b : SExpr)
  | lt (a b : SExpr)
  | le (a b : SExpr)
  | eq (a b : SExpr)
  | not (a : SExpr)
  /-- `len(a)` of a slice, an array or a map. -/
  | len (a : SExpr)
  /-- `a[i]`, or 0 if `a` has no element `i`. -/
  | index (a i : SExpr)
  /-- `m[k]`, or `d` if the map has no entry for `k`. -/
  | mapGet (m k d : SExpr)
  /-- 1 if the map `m` has an entry for `k`. -/
  | mapHas (m k : SExpr)
  /-- `forall i < n :: body`: the body is true for each `i` from 0 to
  `n - 1`. In the body, `bound 0` is `i`. -/
  | all (n body : SExpr)
  /-- The variable of the quantifier number `k` around the expression,
  from the nearest one. -/
  | bound (k : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The variables of the function that the main goroutine started with: its
own variables, or those of its first caller if it is in a call. -/
def mainLocals (s : St) : List Val :=
  let p := s.procs.getD 0 default
  match p.stack.getLast? with
  | some fr => fr.locals
  | none => p.locals

/-- The value of an expression in a state. `env` has the variables of the
quantifiers around it. The length and the capacity of a nil channel (a
negative handle) are 0, as in Go. The cell of a variable that is not made
yet (the address 0) is 0, the zero value. -/
def SExpr.eval (s : St) (env : List Int) : SExpr → Val
  | .lit n => .int n
  | .var i => (mainLocals s).getD i (.int 0)
  | .chanLen ch =>
    let h := (ch.eval s env).toInt
    .int (if h < 0 then 0 else ((s.chans.getD (idx h) default).buf.length : Int))
  | .chanCap ch =>
    let h := (ch.eval s env).toInt
    .int (if h < 0 then 0 else ((s.chans.getD (idx h) default).cap : Int))
  | .cell addr =>
    let a := (addr.eval s env).toInt
    if a ≤ 0 then .int 0 else cellAt s a
  | .add a b => .int ((a.eval s env).toInt + (b.eval s env).toInt)
  | .sub a b => .int ((a.eval s env).toInt - (b.eval s env).toInt)
  | .mul a b => .int ((a.eval s env).toInt * (b.eval s env).toInt)
  | .lt a b => .int (if (a.eval s env).toInt < (b.eval s env).toInt then 1 else 0)
  | .le a b => .int (if (a.eval s env).toInt ≤ (b.eval s env).toInt then 1 else 0)
  | .eq a b => .int (if a.eval s env = b.eval s env then 1 else 0)
  | .not a => .int (if (a.eval s env).toInt = 0 then 1 else 0)
  | .len a => .int (a.eval s env).items.length
  | .index a i => (a.eval s env).items.getD (i.eval s env).toInt.toNat (.int 0)
  | .mapGet m k d => getEntry (m.eval s env).items (k.eval s env) (d.eval s env)
  | .mapHas m k => .int (if (m.eval s env).items.any (fun e => e.key == k.eval s env) then 1 else 0)
  | .all n body =>
    .int (if (List.range (n.eval s env).toInt.toNat).all
      (fun i => (body.eval s ((i : Int) :: env)).toInt != 0) then 1 else 0)
  | .bound k => .int (env.getD k 0)

/-- The condition `e` is true in the state `s`. -/
def holds (e : SExpr) (s : St) : Bool := (e.eval s []).toInt != 0

/-- `P` holds in each state that the system can reach. -/
def Always (sys : Sys) (P : St → Prop) : Prop :=
  ∀ s, Reachable sys s → P s

/-! ## Liveness: every goroutine ends

`checkTerm` checks that the reachable states have no cycle: it puts them in
layers, so that each step goes to a lower layer, and it checks that in each
state with no step, each goroutine is at its end. Then every execution, in
every schedule, ends with each goroutine at its end (`checkTerm_sound`). No
fairness assumption is necessary, because the property holds for every
schedule. A program that can run forever (a spin lock, a server) has a
cycle, and the check fails.
-/

/-- Each goroutine is at its end. -/
def allDone (sys : Sys) (s : St) : Bool :=
  s.procs.all fun p => instrOf sys p == .halt

/-- The layer of a state, if it has one. -/
def rankOf (R : List (St × Nat)) (s : St) : Option Nat :=
  (R.find? (fun e => e.1 == s)).map (·.2)

/-- Put the states in layers: a state goes in layer k when each of its
successors is in a layer below k. -/
def layers (sys : Sys) (S : List St) : Nat → List (St × Nat) → Nat → List (St × Nat)
  | 0, R, _ => R
  | fuel + 1, R, k =>
    let ready := S.filter fun s =>
      (rankOf R s).isNone && (successors sys s).all (fun t => (rankOf R t).isSome)
    if ready.isEmpty then R else layers sys S fuel (R ++ ready.map (·, k)) (k + 1)

/-- Each step from a state goes to a state in a lower layer. -/
def decreases (sys : Sys) (R : List (St × Nat)) (s : St) : Bool :=
  match rankOf R s with
  | none => false
  | some r => (successors sys s).all fun t =>
    match rankOf R t with
    | some r' => decide (r' < r)
    | none => false

def checkTerm (sys : Sys) (fuel : Nat) : Bool :=
  let S := closure sys fuel [initial sys]
  let R := layers sys S fuel [] 0
  S.contains (initial sys) &&
  S.all (fun s => (successors sys s).all (fun t => S.contains t)) &&
  S.all (fun s => decreases sys R s) &&
  S.all (fun s => !(successors sys s).isEmpty || allDone sys s) &&
  S.all (fun s => !mainDone sys s || allDone sys s)

/-- `P` holds now, or there is a step and `P` eventually holds after each
step: on every path from the state, `P` eventually holds. -/
inductive Eventually (sys : Sys) (P : St → Prop) : St → Prop where
  | now {s : St} : P s → Eventually sys P s
  | later {s : St} : successors sys s ≠ [] → (∀ t ∈ successors sys s, Eventually sys P t) →
      Eventually sys P s

theorem Eventually.mono {sys : Sys} {P Q : St → Prop} (hpq : ∀ s, P s → Q s) :
    ∀ {s}, Eventually sys P s → Eventually sys Q s := by
  intro s h
  induction h with
  | now hp => exact .now (hpq _ hp)
  | later hne _ ih => exact .later hne ih

/-- In every execution from a reachable state where `P` holds, `Q` holds later. -/
def LeadsTo (sys : Sys) (P Q : St → Prop) : Prop :=
  ∀ s, Reachable sys s → P s → Eventually sys Q s

/-- Every execution ends with each goroutine at its end, and main is the
last one: the end of main, which ends the program in Go, stops no goroutine
before its end. -/
def Terminates (sys : Sys) : Prop :=
  ∀ s, Reachable sys s → (mainDone sys s = true → allDone sys s = true) ∧
    Eventually sys (fun t => allDone sys t = true) s

theorem checkTerm_sound (sys : Sys) (fuel : Nat) (h : checkTerm sys fuel = true) :
    Terminates sys := by
  simp only [checkTerm, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨hinit, hclosed⟩, hdec⟩, hend⟩, hmain⟩ := h
  generalize hS : closure sys fuel [initial sys] = S at *
  generalize hR : layers sys S fuel [] 0 = R at *
  have hclosed' : ∀ s ∈ S, ∀ t ∈ successors sys s, t ∈ S := fun s hs t ht => by
    simpa using hclosed s hs t ht
  -- For each state of S with layer r, P eventually holds: by induction on r.
  have key : ∀ r, ∀ s ∈ S, rankOf R s = some r → Eventually sys (fun t => allDone sys t = true) s := by
    intro r
    induction r using Nat.strongRecOn with
    | _ r ih =>
      intro s hs hr
      by_cases hne : successors sys s = []
      · have := hend s hs
        simp [hne] at this
        exact .now this
      · refine .later hne fun t ht => ?_
        have hd := hdec s hs
        simp only [decreases, hr] at hd
        have := (List.all_eq_true.mp hd) t ht
        cases hrt : rankOf R t with
        | none => simp [hrt] at this
        | some r' =>
          simp [hrt] at this
          exact ih r' this t (hclosed' s hs t ht) hrt
  intro s hs
  have hm := reachable_mem hinit hclosed' s hs
  refine ⟨fun hdone => by simpa [hdone] using hmain s hm, ?_⟩
  have hd := hdec s hm
  cases hr : rankOf R s with
  | none => simp [decreases, hr] at hd
  | some r => exact key r s hm hr

/-- Goroutine `i` waits at a `Lock` or `RLock`. -/
def waitingLock (sys : Sys) (s : St) (i : Nat) : Prop :=
  i < s.procs.length ∧ ∃ mu,
    let inst := instrOf sys (s.procs.getD i default)
    inst = .lock mu ∨ inst = .rwLock mu ∨ inst = .rlock mu

/-- If every execution ends, a goroutine that waits for a lock gets it:
it does not wait there forever. -/
theorem lock_leadsTo (sys : Sys) (hterm : Terminates sys) (i : Nat) :
    LeadsTo sys (fun s => waitingLock sys s i) (fun s => ¬ waitingLock sys s i) := by
  intro s hs _
  apply Eventually.mono _ (hterm s hs).2
  intro t hdone
  rintro ⟨hi, mu, hmu⟩
  simp only [allDone, List.all_eq_true] at hdone
  have := hdone (t.procs.getD i default) (by simp [List.getD_eq_getElem?_getD, hi])
  rcases hmu with h | h | h <;> rw [h] at this <;> simp at this

/-! ## Certificates

The checks above compute the reachable states in the kernel, which computes
each state's successors many times. A certificate is faster: compiled code
computes each reachable state, the indexes of its successors, and its layer;
`conc_cert%` puts them in the proof; and the kernel only checks them,
with one computation of the successors of each state.

The kernel finds the entry `j` for each step that goes to it. So the entries
are in a tree, where that takes a few steps, and not in a list, where it
takes `j` steps.
-/

/-- An entry: a state, its layer, and the indexes of its successors. -/
abbrev Entry := St × Nat × List Nat

/-- The certificate of a system: a tree of entries. The entry 0 is at the
root. The entries 1, 3, 5, … are the entries 0, 1, 2, … of the left tree, and
the entries 2, 4, 6, … are those of the right tree. -/
inductive Cert where
  | nil
  | node (entry : Entry) (left right : Cert)
  deriving Inhabited, Lean.ToExpr

/-- The entry `j`. -/
def Cert.get? : Cert → Nat → Option Entry
  | .nil, _ => none
  | .node e l r, j =>
    match j with
    | 0 => some e
    | j + 1 => bif Nat.beq (j % 2) 0 then l.get? (j / 2) else r.get? (j / 2)

def Cert.toList : Cert → List Entry
  | .nil => []
  | .node e l r => e :: (l.toList ++ r.toList)

/-- `p` is true for each entry. -/
def Cert.all (p : Entry → Bool) : Cert → Bool
  | .nil => true
  | .node e l r => p e && (l.all p && r.all p)

theorem Cert.get?_mem {C : Cert} {j : Nat} {e : Entry} (h : C.get? j = some e) :
    e ∈ C.toList := by
  induction C generalizing j with
  | nil => simp [Cert.get?] at h
  | node e' l r ihl ihr =>
    cases j with
    | zero => simp only [Cert.get?, Option.some.injEq] at h; simp [Cert.toList, h]
    | succ j =>
      simp only [Cert.get?, cond_eq_ite] at h
      split at h
      · simp [Cert.toList, ihl h]
      · simp [Cert.toList, ihr h]

theorem Cert.all_iff {C : Cert} {p : Entry → Bool} :
    C.all p = true ↔ ∀ e ∈ C.toList, p e = true := by
  induction C with
  | nil => simp [Cert.all, Cert.toList]
  | node e l r ihl ihr =>
    simp only [Cert.all, Cert.toList, Bool.and_eq_true, ihl, ihr, List.mem_cons, List.mem_append]
    constructor
    · rintro ⟨he, hl, hr⟩ x (rfl | hx | hx)
      · exact he
      · exact hl x hx
      · exact hr x hx
    · intro h
      exact ⟨h e (.inl rfl), fun x hx => h x (.inr (.inl hx)), fun x hx => h x (.inr (.inr hx))⟩

/-- The states `ts` are those of the entries `js`. With `term`, each entry is
in a layer below `r`. -/
def successorsOK (C : Cert) (term : Bool) (r : Nat) : List St → List Nat → Bool
  | [], [] => true
  | t :: ts, j :: js =>
    match C.get? j with
    | some e => decide (e.1 = t) && (!term || decide (e.2.1 < r)) && successorsOK C term r ts js
    | none => false
  | _, _ => false

/-- The checks of one entry: the successors are the listed states, and the
state is not deadlocked or panicked and has no data race. With `term`, each step goes to a lower
layer, and a state with no step, or where main is at its end, has each
goroutine at its end. -/
def entryOK (sys : Sys) (C : Cert) (term : Bool) (e : Entry) : Bool :=
  let (s, r, js) := e
  successorsOK C term r (successors sys s) js &&
  !deadlocked sys s && !s.panicked && !raced sys s &&
  (!term || ((!js.isEmpty || allDone sys s) && (!mainDone sys s || allDone sys s)))

/-- The checks of one entry of the search for a data race. -/
def raceEntryOK (sys : Sys) (C : Cert) (e : Entry) : Bool :=
  successorsOK C false 0 (raceSuccessors sys e.1) e.2.2 && !raced sys e.1

/-- The certificates of a system: the reachable states, and the states of
the search for a data race (`RaceReachable`). The second one is `nil` if no
reachable state has a step of `hiddenSteps`: the two sets are then the same. -/
structure Certs where
  states : Cert
  race : Cert
  deriving Inhabited, Lean.ToExpr

/-- The check of the reachable states. -/
def checkStates (sys : Sys) (C : Cert) (term : Bool) : Bool :=
  (C.get? 0).map (·.1) == some (initial sys) && C.all (entryOK sys C term)

/-- The check of the search for a data race. -/
def checkRace (sys : Sys) (C : Certs) : Bool :=
  C.states.all (fun e => (hiddenSteps sys e.1).isEmpty) ||
  ((C.race.get? 0).map (·.1) == some (initial sys) && C.race.all (raceEntryOK sys C.race))

def checkCert (sys : Sys) (C : Certs) (term : Bool) : Bool :=
  checkStates sys C.states term && checkRace sys C

theorem successorsOK_mem {C : Cert} {term : Bool} {r : Nat} {ts : List St} {js : List Nat}
    (h : successorsOK C term r ts js = true) :
    ∀ t ∈ ts, ∃ e ∈ C.toList, e.1 = t ∧ (term = true → e.2.1 < r) := by
  induction ts generalizing js with
  | nil => simp
  | cons t ts ih =>
    cases js with
    | nil => simp [successorsOK] at h
    | cons j js =>
      simp only [successorsOK] at h
      split at h
      · rename_i e he
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
          Bool.not_eq_eq_eq_not, Bool.not_true] at h
        obtain ⟨⟨hst, hlow⟩, hrest⟩ := h
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨e, Cert.get?_mem he, hst, fun ht => by simpa [ht] using hlow⟩
        · exact ih hrest u hu
      · simp at h

theorem successorsOK_nil {C : Cert} {term : Bool} {r : Nat} {ts : List St}
    (h : successorsOK C term r ts [] = true) : ts = [] := by
  cases ts with
  | nil => rfl
  | cons => simp [successorsOK] at h

theorem cert_mem {sys : Sys} {C : Cert} {term : Bool} (h : checkStates sys C term = true) :
    ∀ s, Reachable sys s → ∃ e ∈ C.toList, e.1 = s := by
  simp only [checkStates, Bool.and_eq_true, Cert.all_iff] at h
  obtain ⟨hinit, hall⟩ := h
  intro s hs
  induction hs with
  | init =>
    cases hC : C.get? 0 with
    | none => simp [hC] at hinit
    | some e => exact ⟨e, Cert.get?_mem hC, by simpa [hC] using hinit⟩
  | step _ ht ih =>
    obtain ⟨e, he, rfl⟩ := ih
    have hok := hall e he
    obtain ⟨s, r, js⟩ := e
    simp only [entryOK, Bool.and_eq_true] at hok
    obtain ⟨e', he', heq, _⟩ := successorsOK_mem hok.1.1.1.1 _ ht
    exact ⟨e', he', heq⟩

/-- A certificate that passes the check proves that the search for a data
race finds none. -/
theorem cert_race {sys : Sys} {C : Certs} {term : Bool} (h : checkCert sys C term = true) :
    ∀ s, RaceReachable sys s → raced sys s = false := by
  simp only [checkCert, checkRace, Bool.and_eq_true, Bool.or_eq_true, Cert.all_iff] at h
  obtain ⟨hstates, hnone | ⟨hinit, hall⟩⟩ := h
  · -- No hidden step: each state of the search is a reachable state.
    have hreach : ∀ s, RaceReachable sys s → Reachable sys s := by
      intro s hs
      induction hs with
      | init => exact .init
      | step _ ht ih =>
        obtain ⟨e, he, rfl⟩ := cert_mem hstates _ ih
        have hno := hnone e he
        simp only [List.isEmpty_iff] at hno
        rw [raceSuccessors, hno, List.append_nil] at ht
        exact .step ih ht
    intro s hs
    obtain ⟨e, he, rfl⟩ := cert_mem hstates s (hreach s hs)
    simp only [checkStates, Bool.and_eq_true, Cert.all_iff] at hstates
    have hok := hstates.2 e he
    obtain ⟨s, r, js⟩ := e
    simp only [entryOK, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
    exact hok.1.2
  · have hmem : ∀ s, RaceReachable sys s → ∃ e ∈ C.race.toList, e.1 = s := by
      intro s hs
      induction hs with
      | init =>
        cases hC : C.race.get? 0 with
        | none => simp [hC] at hinit
        | some e => exact ⟨e, Cert.get?_mem hC, by simpa [hC] using hinit⟩
      | step _ ht ih =>
        obtain ⟨e, he, rfl⟩ := ih
        have hok := hall e he
        simp only [raceEntryOK, Bool.and_eq_true] at hok
        obtain ⟨e', he', heq, _⟩ := successorsOK_mem hok.1 _ ht
        exact ⟨e', he', heq⟩
    intro s hs
    obtain ⟨e, he, rfl⟩ := hmem s hs
    have hok := hall e he
    simp only [raceEntryOK, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
    exact hok.2

/-- A certificate that passes the check proves that no reachable state is
deadlocked or panicked or has a data race, and that the search for a data race
finds none. -/
theorem cert_safe (sys : Sys) (C : Certs) (term : Bool) (h : checkCert sys C term = true) :
    Safe sys := by
  refine ⟨?_, cert_race h⟩
  simp only [checkCert, Bool.and_eq_true] at h
  replace h := h.1
  intro s hs
  obtain ⟨e, he, rfl⟩ := cert_mem h s hs
  simp only [checkStates, Bool.and_eq_true, Cert.all_iff] at h
  have hok := h.2 e he
  obtain ⟨s, r, js⟩ := e
  simp only [entryOK, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
  exact ⟨hok.1.1.1.2, hok.1.1.2, hok.1.2⟩

/-- A certificate with `term` that passes the check proves that every
execution ends with each goroutine at its end. -/
theorem cert_terminates (sys : Sys) (Cs : Certs) (h : checkCert sys Cs true = true) :
    Terminates sys := by
  simp only [checkCert, Bool.and_eq_true] at h
  replace h := h.1
  generalize Cs.states = C at h
  have hmem := cert_mem h
  simp only [checkStates, Bool.and_eq_true, Cert.all_iff] at h
  have hall := h.2
  -- By induction on the layer of the entry.
  have key : ∀ r, ∀ e ∈ C.toList, e.2.1 = r →
      Eventually sys (fun t => allDone sys t = true) e.1 := by
    intro r
    induction r using Nat.strongRecOn with
    | _ r ih =>
      intro e he hr
      have hok := hall e he
      obtain ⟨s, r', js⟩ := e
      simp only at hr
      subst hr
      simp only [entryOK, Bool.and_eq_true, Bool.not_true, Bool.false_or] at hok
      obtain ⟨⟨⟨⟨hsucc, _⟩, _⟩, _⟩, hend, _⟩ := hok
      by_cases hne : successors sys s = []
      · refine .now ?_
        cases js with
        | nil => simpa using hend
        | cons j js => simp [hne, successorsOK] at hsucc
      · refine .later hne fun t ht => ?_
        obtain ⟨e', he', rfl, hlow⟩ := successorsOK_mem hsucc t ht
        exact ih _ (hlow rfl) e' he' rfl
  intro s hs
  obtain ⟨e, he, rfl⟩ := hmem s hs
  refine ⟨fun hdone => ?_, key _ e he rfl⟩
  have hok := hall e he
  simp only [entryOK, Bool.and_eq_true, Bool.not_true, Bool.false_or] at hok
  simpa [hdone] using hok.2.2

/-- The condition `e` is true in each state of the certificate. -/
def checkInv (C : Certs) (e : SExpr) : Bool :=
  C.states.all fun en => holds e en.1

/-- A certificate that passes the check, and where the condition `e` is true
in each state, proves that `e` is true in each reachable state. -/
theorem cert_always (sys : Sys) (C : Certs) (term : Bool) (e : SExpr)
    (h : checkCert sys C term = true) (hi : checkInv C e = true) :
    Always sys (fun s => holds e s = true) := by
  simp only [checkCert, Bool.and_eq_true] at h
  intro s hs
  obtain ⟨en, hen, rfl⟩ := cert_mem h.1 s hs
  exact Cert.all_iff.mp hi en hen

deriving instance Hashable for Val, Frame, Proc, Chan, RWWriter, RWMutex, Ctx, St

/-- The tree of the entries `i`, `i + step`, `i + 2 * step`, … -/
def Cert.ofArray (a : Array Entry) : (fuel : Nat) → (i step : Nat) → Cert
  | 0, _, _ => .nil
  | fuel + 1, i, step =>
    if h : i < a.size then
      .node a[i] (ofArray a fuel (i + step) (2 * step)) (ofArray a fuel (i + 2 * step) (2 * step))
    else .nil

/-- The layer of each state, from the indexes of its successors: one more than
the highest layer of a successor. It is 0 for a state that does not always come
to an end; the check with `term` then fails. -/
def layersOf (succs : Array (List Nat)) : Array Nat := Id.run do
  let mut preds : Array (List Nat) := .replicate succs.size []
  let mut left : Array Nat := succs.map (·.length)
  for h : i in [0:succs.size] do
    for j in succs[i]'(Membership.get_elem_helper h rfl) do
      preds := preds.modify j (i :: ·)
  let mut layer : Array Nat := .replicate succs.size 0
  -- The states whose successors all have a layer.
  let mut ready := (Array.range succs.size).filter (left.getD · 0 == 0)
  let mut k := 0
  while k < ready.size do
    let j := ready.getD k 0
    k := k + 1
    for i in preds.getD j [] do
      layer := layer.modify i (max · (layer.getD j 0 + 1))
      left := left.modify i (· - 1)
      if left.getD i 0 == 0 then ready := ready.push i
  return layer

def Val.size : Val → Nat
  | .cons h t => h.size + t.size
  | _ => 1

/-- About the number of values in a state. -/
def St.size (s : St) : Nat :=
  let vals (vs : List Val) := vs.foldl (fun n v => n + v.size) 1
  let n := s.procs.foldl (fun n p =>
    p.stack.foldl (fun n f => n + vals f.locals) (n + vals p.locals)) (vals s.cells)
  s.chans.foldl (fun n c => n + vals c.buf) n + s.wgs.length + s.mutexes.length +
    s.rwMutexes.length + s.ctxs.length

/-- The certificate of the states that `step` reaches from `start`, or none if
there are more than `limit` states, or if these have more than `100 * limit`
values: the states of a program can grow without end. It is compiled code that
no proof depends on: the kernel checks its result. -/
def certificateOf (step : St → List St) (start : St) (limit : Nat) : Option Cert := Id.run do
  let mut states := #[start]
  let mut index : Std.HashMap St Nat := Std.HashMap.emptyWithCapacity.insert start 0
  let mut succs : Array (List Nat) := #[]
  let mut size := 0
  while h : succs.size < states.size do
    if states.size > limit || size > 100 * limit then return none
    let mut js := []
    for t in step states[succs.size] do
      match index[t]? with
      | some j => js := j :: js
      | none =>
        js := states.size :: js
        index := index.insert t states.size
        states := states.push t
        size := size + t.size
    succs := succs.push js.reverse
  let layer := layersOf succs
  let entries := states.mapIdx fun i s => (s, layer.getD i 0, succs.getD i [])
  return some (.ofArray entries (entries.size.log2 + 1) 0 1)

/-- The certificates of a system, or none if one of them is too large (see
`certificateOf`). -/
def certificate (sys : Sys) (limit : Nat) : Option Certs := do
  let states ← certificateOf (successors sys) (initial sys) limit
  if states.all (fun e => (hiddenSteps sys e.1).isEmpty) then return ⟨states, .nil⟩
  return ⟨states, ← certificateOf (raceSuccessors sys) (initial sys) limit⟩

open Lean Elab Term Meta in
/-- `conc_cert% sys` computes the certificate of `sys` with compiled code,
and puts it in the term as a literal. The kernel checks it (`checkCert`). -/
elab "conc_cert% " sys:term : term => do
  let limit : Nat := 100000
  let sysE ← elabTerm sys (some (mkConst ``Sys))
  let certE := mkApp2 (mkConst ``certificate) sysE (toExpr limit)
  -- The search does not count for maxHeartbeats: that is for the elaborator.
  let beats ← IO.getNumHeartbeats
  let cert ← unsafe evalExpr (Option Certs) (← inferType certE) certE
  IO.setNumHeartbeats beats
  match cert with
  | some C => return toExpr C
  | none => throwError "the program has more than {limit} reachable states, \
      or its states are too large: the proof needs a smaller program"

/-! ## A counterexample trace, for `go2lean explore` -/

/-- A state and the steps to it: (goroutine, function, pc) of each step. -/
abbrev Path := St × List (Nat × Nat × Nat)

/-- The step that goroutine `i` took from `s` to `t`. -/
def stepLabel (s : St) : Nat → Nat × Nat × Nat := fun i =>
  let p := s.procs.getD i default
  (i, p.fid, p.pc)

/-- Breadth-first search for a deadlocked or panicked state, a state with a
race (`raced`), or a state where one of the conditions `invs` is false. With
`race`, it is the search for a data race (`RaceReachable`), and finds only
that. It gives the states that it has seen too. -/
partial def findBad (sys : Sys) (invs : List SExpr) (race : Bool) (fuel : Nat)
    (frontier : List Path) (seen : List St) : Option Path × List St :=
  match fuel with
  | 0 => (none, seen)
  | fuel + 1 =>
    match frontier.find? (fun (s, _) => raced sys s ||
        !race && (deadlocked sys s || s.panicked || invs.any (fun e => !holds e s))) with
    | some bad => (some bad, seen)
    | none =>
      let next := frontier.flatMap fun (s, path) =>
        if s.panicked then [] else
        (List.range s.procs.length).flatMap fun i =>
          let p := s.procs.getD i default
          (stepProc sys s i p ++ rendezvous sys s i p ++ (if race then hiddenStep sys s i p else [])).map
            fun t => (t, path ++ [stepLabel s i])
      let fresh := next.foldl (fun (acc : List Path × List St) (t, path) =>
        if acc.2.contains t then acc else (acc.1 ++ [(t, path)], acc.2 ++ [t])) ([], seen)
      if fresh.1.isEmpty then (none, fresh.2) else findBad sys invs race fuel fresh.1 fresh.2

/-- Print the result of the search: the steps to a bad state, with the Go
position of each step. `invs` are the `//lean:always` conditions, each with
its Go text. -/
def explore (sys : Sys) (invs : List (String × SExpr) := []) (fuel : Nat := 100000) :
    IO UInt32 := do
  let (found, seen) := findBad sys (invs.map (·.2)) false fuel [(initial sys, [])] [initial sys]
  let n := seen.length
  -- The search for a data race that a default case hides.
  let hidden := found.isNone && seen.any (fun s => !(hiddenSteps sys s).isEmpty)
  let bad := if hidden then (findBad sys [] true fuel [(initial sys, [])] [initial sys]).1 else found
  match bad with
  | none =>
    let also := if invs.isEmpty then "" else s!", and each invariant holds,"
    IO.println s!"no deadlock, no panic and no data race{also} in {n} reachable states"
    return 0
  | some (s, path) =>
    let broken := invs.filter fun (_, e) => !holds e s
    if s.panicked && !hidden then IO.println "PANIC"
    else if cellRaced sys s then IO.println "DATA RACE"
    else if wgRaced sys s then IO.println "WAITGROUP RACE"
    else if deadlocked sys s then IO.println "DEADLOCK"
    else for (text, _) in broken do IO.println s!"INVARIANT {text} is false"
    if hidden then
      IO.println "that the default case of a select hides: in Go, a default case that runs because \
        a buffered channel is full or empty puts no order between the goroutines, so here it can \
        run at any time"
    IO.println s!"after {path.length} steps:"
    for (g, fid, pc) in path do
      let f := sys.funcs.getD fid default
      IO.println s!"  goroutine {g} ({f.name}): {f.pos.getD pc "?"}"
    if !s.panicked && cellRaced sys s then
      IO.println "the goroutines that use the same variable with no lock, in either order:"
    else if !s.panicked && wgRaced sys s then
      IO.println "the first Add of a WaitGroup (from the counter 0), and a Wait with no order between them:"
    else if s.panicked || deadlocked sys s then
      IO.println "the goroutines that cannot continue:"
    else
      IO.println "the goroutines are at:"
    for i in List.range s.procs.length do
      let p := s.procs.getD i default
      let f := sys.funcs.getD p.fid default
      -- For a data race: only the goroutines that are in a conflict.
      let inRace := match accessOf sys p with
        | some a => (List.range s.procs.length).any fun j =>
          j != i && ((accessOf sys (s.procs.getD j default)).map (conflict a)).getD false
        | none => false
      let what := match accessOf sys p with
        | some (_, true, _) => " (a write)"
        | some (_, false, _) => " (a read)"
        | none => ""
      if !s.panicked && !cellRaced sys s && wgRaced sys s then
        let waits := fun w => s.procs.any (atWait sys w)
        let adds := s.procs.any fun q => ((wgStart sys s q).map (atWait sys · p)).getD false
        if ((wgStart sys s p).map waits).getD false then
          IO.println s!"  goroutine {i} ({f.name}) at {f.pos.getD p.pc "?"} (an Add)"
        else if adds then IO.println s!"  goroutine {i} ({f.name}) at {f.pos.getD p.pc "?"} (a Wait)"
      else if !s.panicked && raced sys s then
        if inRace then IO.println s!"  goroutine {i} ({f.name}) at {f.pos.getD p.pc "?"}{what}"
      else if instrOf sys p != .halt then
        IO.println s!"  goroutine {i} ({f.name}) at {f.pos.getD p.pc "?"}"
    return 1

/-! ## The outcomes, for the differential test

`outcomes` prints each way in which a run of the system can end. The
differential test (`go2lean run-diff`) runs the program in Go, and each
outcome of Go must be one of these. It is compiled code, and no proof uses it.
-/

/-- The text of a value: the differential test writes a Go value in the same
way. -/
partial def Val.text : Val → String
  | .int n => toString n
  | v => "[" ++ ",".intercalate (v.items.map Val.text) ++ "]"

/-- The reachable states and the numbers of the successors of each one, or
`none` for the successors if there are more than `limit` states. -/
partial def graph (sys : Sys) (limit : Nat) (step : St → List St := successors sys)
    (start : List St := [initial sys]) : Array St × Option (Array (Array Nat)) := Id.run do
  let mut states := (Std.HashSet.ofList start).toArray
  let mut index : Std.HashMap St Nat := Std.HashMap.ofList (states.mapIdx (fun i s => (s, i))).toList
  let mut succs : Array (Array Nat) := #[]
  while succs.size < states.size do
    if limit < states.size then return (states, none)
    let mut out := #[]
    for t in step states[succs.size]! do
      match index[t]? with
      | some k => out := out.push k
      | none =>
        out := out.push states.size
        index := index.insert t states.size
        states := states.push t
    succs := succs.push out
  return (states, some succs)

/-- The program can run forever: the states have a cycle. A state goes away
when each of its successors has gone; the states that stay reach a cycle. -/
def cyclic (succs : Array (Array Nat)) : Bool := Id.run do
  let mut left := succs.map (·.size)
  let mut preds : Array (Array Nat) := succs.map (fun _ => #[])
  for h : i in [0:succs.size] do
    for t in succs[i] do preds := preds.modify t (·.push i)
  let mut work := (List.range succs.size).filter (fun i => left[i]! = 0)
  let mut gone := 0
  while !work.isEmpty do
    let i := work.head!
    work := work.tail!
    gone := gone + 1
    for p in preds[i]! do
      left := left.modify p (· - 1)
      if left[p]! = 0 then work := p :: work
  return gone < succs.size

/-- Print the outcomes of the system, one on a line: `panic`, `race`,
`waitgroup` (an `Add` in a race with a `Wait`), `deadlock`, `forever` and, for
each state where main is at its end, `end` with the variables of main and the
cells. `more` says that there are more than `limit` states. -/
def outcomes (name : String) (sys : Sys) (limit : Nat) : IO Unit := do
  let say := fun (what : String) => IO.println s!"OUTCOME {name} {what}"
  let (states, succs) := graph sys limit
  say s!"states {states.size}"
  if states.any (·.panicked) then say "panic"
  -- The races that a default case hides too: the search goes on from the states
  -- after such a case. (From the other states, `hiddenSteps` can go past a panic
  -- of the program itself, and the races after that are none.)
  let hidden := states.toList.flatMap fun s =>
    if s.panicked then [] else
    (List.range s.procs.length).flatMap fun i =>
      let p := s.procs.getD i default
      match instrOf sys p with
      | .select _ _ => hiddenStep sys s i p
      | _ => []
  let (hiddenStates, raceSuccs) := graph sys limit (raceSuccessors sys) hidden
  if states.any (cellRaced sys) || hiddenStates.any (cellRaced sys) then say "race"
  if states.any (wgRaced sys) || hiddenStates.any (wgRaced sys) then say "waitgroup"
  if succs.isSome && raceSuccs.isNone then say "more"
  match succs with
  | none => say "more"
  | some succs =>
    if states.any (deadlocked sys) then say "deadlock"
    if cyclic succs then say "forever"
  let mut seen : Std.HashSet String := {}
  for s in states do
    if mainDone sys s && !s.panicked then
      let text := s!"{(Val.list (mainLocals s)).text} {(Val.list s.cells).text}"
      if !seen.contains text then
        seen := seen.insert text
        say s!"end {text}"

end Go2Lean.Conc
