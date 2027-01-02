/-
Proofs of the contracts of package strcase, and the headline theorems of the
corpus entry (corpus/iancoleman-strcase/README.md): `ToSnake_returns` and
`ToSnake_changes`, at the end of the file.
-/
import strcase_gen

open Go2Lean Std.WP
set_option linter.unusedVariables false

namespace strcase

/-! ## What the second theorem is about -/

/-- A separator: space, `_`, `-` or `.`. -/
def isSep (c : UInt8) : Bool := c == 32 || c == 95 || c == 45 || c == 46

/-- An ASCII capital letter in lower case. Each other byte is the same. -/
def low (c : UInt8) : UInt8 := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c

/-- The bytes without the separators, with the ASCII capital letters in lower case. -/
def core (l : List UInt8) : List UInt8 := (l.filter (!isSep ·)).map low

/-- A byte that a result can have: no ASCII capital letter, no space, no `-` and no `.`. -/
def okc (c : UInt8) : Bool := !(decide (65 ≤ c) && decide (c ≤ 90)) && c != 32 && c != 45 && c != 46

/-! ## `ToSnake`, with an invariant that says what is written -/

/-- What the loop has written, `l`, after `i` bytes of `s`. -/
def Q (s l : List UInt8) (i : Int64) : Prop := core l = core (s.take i.toInt.toNat) ∧ l.all okc = true

/-- `ToScreamingDelimited` with the arguments of `ToSnake`, and `Q` in the invariant. `snakeLoop_eq` says
that it is the same program. -/
def snakeLoop (s : GoString) : GoM GoString := do
  let mut s_1 := s
  s_1 := (← Std.stringsTrimSpace s_1)
  let mut n : Go2Lean.Builder := ({} : Go2Lean.Builder)
  let r ← Std.builderGrow n (s_1.len + (2 : Int64))
  n := r
  let xs := GoString.toSlice s_1
  let n_1 := xs.len
  let mut i : Int64 := 0
  while i < n_1
    invariant done =>
      (0 ≤ i.toInt ∧ i.toInt ≤ n_1.toInt) ∧
        ((xs.size : Int) = n_1.toInt) ∧
        (((Std.builderString n).size : Int) ≤ (3 * i.toInt)) ∧ Q s_1.data.toList n.data.data.toList i ∧
        (done → ¬ i < n_1)
    decreasing (n_1.toInt - i.toInt).toNat
  do
    let mut v : UInt8 := (← xs.get i)
    let i_1 : Int64 := i
    i := i + 1
    let vIsCap : Bool := decide ((v ≥ 65) ∧ (v ≤ 90))
    let vIsLow : Bool := decide ((v ≥ 97) ∧ (v ≤ 122))
    if vIsLow && false then
      v := v + (65 : UInt8)
      v := v - (97 : UInt8)
    else
      if vIsCap && (!false) then
        v := v + (97 : UInt8)
        v := v - (65 : UInt8)
    if (i_1 + (1 : Int64)) < s_1.len then
      let next : UInt8 := (← s_1.get (i_1 + (1 : Int64)))
      let vIsNum : Bool := decide ((v ≥ 48) ∧ (v ≤ 57))
      let nextIsCap : Bool := decide ((next ≥ 65) ∧ (next ≤ 90))
      let nextIsLow : Bool := decide ((next ≥ 97) ∧ (next ≤ 122))
      let nextIsNum : Bool := decide ((next ≥ 48) ∧ (next ≤ 57))
      if ((vIsCap && (nextIsLow || nextIsNum)) || (vIsLow && (nextIsCap || nextIsNum))) || (vIsNum && (nextIsCap || nextIsLow)) then
        let prevIgnore : Bool := (← if (((default : GoString) ≠ (default : GoString)) ∧ (i_1 > 0)) then (do return (← Std.stringsContainsAny (← GoString.ofRuneM (conv (← s_1.get (i_1 - (1 : Int64))) : Int32)) (default : GoString))) else pure false)
        if !prevIgnore then
          if vIsCap && nextIsLow then
            let prevIsCap : Bool := (← if (← if (i_1 > 0) then (do return decide ((← s_1.get (i_1 - (1 : Int64))) ≥ 65)) else pure false) then (do return decide ((← s_1.get (i_1 - (1 : Int64))) ≤ 90)) else pure false)
            if prevIsCap then
              let r_1 ← Std.builderWriteByte n 95
              n := r_1.2
          let r_2 ← Std.builderWriteByte n v
          n := r_2.2
          if (vIsLow || vIsNum) || nextIsNum then
            let r_3 ← Std.builderWriteByte n 95
            n := r_3.2
          continue
    if (← if ((((v = 32) ∨ (v = 95)) ∨ (v = 45)) ∨ (v = 46)) then (do return (!(← Std.stringsContainsAny (← GoString.ofRuneM (conv v : Int32)) (default : GoString)))) else pure false) then
      let r_4 ← Std.builderWriteByte n 95
      n := r_4.2
    else
      let r_5 ← Std.builderWriteByte n v
      n := r_5.2
  return Std.builderString n


theorem snakeLoop_eq (s : GoString) : ToScreamingDelimited s 95 default false = snakeLoop s := rfl

/-! ## Facts about bytes, each checked for the 256 values -/

theorem u8 {p : UInt8 → Prop} (h : ∀ n : Fin 256, p (UInt8.ofNat n.val)) (w : UInt8) : p w := by
  have := h ⟨w.toNat, w.toNat_lt⟩
  simpa using this

set_option maxRecDepth 100000 in
theorem capv : ∀ w : UInt8, (decide (65 ≤ w ∧ w ≤ 90)) = true → w + 97 - 65 = low w := u8 (by decide)
set_option maxRecDepth 100000 in
theorem capok : ∀ w : UInt8, (decide (65 ≤ w ∧ w ≤ 90)) = true → okc (w + 97 - 65) = true := u8 (by decide)
set_option maxRecDepth 100000 in
theorem capsep : ∀ w : UInt8, (decide (65 ≤ w ∧ w ≤ 90)) = true →
    (((w + 97 - 65 = 32 ∨ w + 97 - 65 = 95) ∨ w + 97 - 65 = 45) ∨ w + 97 - 65 = 46) → isSep w = true := u8 (by decide)
set_option maxRecDepth 100000 in
theorem ncapv : ∀ w : UInt8, ¬(decide (65 ≤ w ∧ w ≤ 90)) = true → w = low w := u8 (by decide)
set_option maxRecDepth 100000 in
theorem ncapok : ∀ w : UInt8, ¬(decide (65 ≤ w ∧ w ≤ 90)) = true →
    ¬(((w = 32 ∨ w = 95) ∨ w = 45) ∨ w = 46) → okc w = true := u8 (by decide)
set_option maxRecDepth 100000 in
theorem ncapok2' : ∀ w : UInt8, ¬(decide (65 ≤ w ∧ w ≤ 90)) = true →
    (decide (97 ≤ w ∧ w ≤ 122) || decide (48 ≤ w ∧ w ≤ 57)) = true → okc w = true := u8 (by decide)
theorem ncapok2 (w : UInt8) (x y z : Bool) (h : ¬(decide (65 ≤ w ∧ w ≤ 90)) = true)
    (h2 : (decide (65 ≤ w ∧ w ≤ 90) && x || decide (97 ≤ w ∧ w ≤ 122) && y || decide (48 ≤ w ∧ w ≤ 57) && z) = true) :
    okc w = true := by
  apply ncapok2' w h
  revert h h2
  generalize decide (65 ≤ w ∧ w ≤ 90) = a
  generalize decide (97 ≤ w ∧ w ≤ 122) = b
  generalize decide (48 ≤ w ∧ w ≤ 57) = c
  revert a b c x y z; decide
theorem ncapsep (w : UInt8) (h : ((w = 32 ∨ w = 95) ∨ w = 45) ∨ w = 46) : isSep w = true := by
  rcases h with ((h | h) | h) | h <;> subst h <;> decide
set_option maxRecDepth 100000 in
theorem core1 : ∀ w : UInt8, core [low w] = core [w] := u8 (by decide)

/-! ## One step of the loop -/

theorem core_append (a b : List UInt8) : core (a ++ b) = core a ++ core b := by simp [core]

theorem Q95 {s l : List UInt8} {i : Int64} (h : Q s l i) : Q s (l ++ [95]) i := by
  refine ⟨?_, ?_⟩
  · rw [core_append, h.1]; simp [core, isSep]
  · rw [List.all_append, h.2]; decide

theorem take_step (s : List UInt8) (i : Int64) (h0 : 0 ≤ i.toInt) (hi : (i + 1).toInt = i.toInt + 1)
    (h : i.toInt.toNat < s.length) :
    s.take (i + 1).toInt.toNat = s.take i.toInt.toNat ++ [s[i.toInt.toNat]!] := by
  have : (i + 1).toInt.toNat = i.toInt.toNat + 1 := by omega
  rw [this, List.take_add_one]
  generalize i.toInt.toNat = k at h
  simp [h]

theorem Qchar {s l : List UInt8} {i : Int64} {v : UInt8} (h0 : 0 ≤ i.toInt) (hi : (i + 1).toInt = i.toInt + 1)
    (hs : i.toInt.toNat < s.length) (hv : v = low s[i.toInt.toNat]!) (ho : okc v = true)
    (h : Q s l i) : Q s (l ++ [v]) (i + 1) := by
  refine ⟨?_, ?_⟩
  · rw [take_step s i h0 hi hs, core_append, core_append, h.1, hv, core1]
  · rw [List.all_append, h.2]; simp [ho]

theorem Qsep {s l : List UInt8} {i : Int64} (h0 : 0 ≤ i.toInt) (hi : (i + 1).toInt = i.toInt + 1)
    (hs : i.toInt.toNat < s.length) (hv : isSep s[i.toInt.toNat]! = true)
    (h : Q s l i) : Q s l (i + 1) := by
  refine ⟨?_, h.2⟩
  rw [take_step s i h0 hi hs, core_append, h.1]
  generalize s[i.toInt.toNat]! = w at hv
  simp [core, hv]

theorem noany (x : GoString) : decide (0 ≤ (Strings.indexAnyGo x default).toInt) = false := by
  rw [decide_eq_false_iff_not, Strings.indexAnyGo_nonneg_iff]
  rintro ⟨e, _, j, hj⟩
  revert hj
  have : (default : GoString).runes = [] := by
    simp [GoString.runes, GoString.runesFrom]
  simp [this]

theorem istep {i n : Int64} (h : i < n) : (i + 1).toInt = i.toInt + 1 := by
  have := Int64.lt_iff_toInt_lt.mp h
  have := n.toInt_lt
  have := i.le_toInt
  rw [Int64.toInt_add, show Int64.toInt 1 = 1 from rfl]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem istep' {i : Int64} (h : 0 < i) : (i - 1).toInt = i.toInt - 1 := by
  have := Int64.lt_iff_toInt_lt.mp h
  have := i.toInt_lt
  have h0 : Int64.toInt 0 = 0 := rfl
  rw [Int64.toInt_sub, show Int64.toInt 1 = 1 from rfl]
  exact Int.bmod_eq_of_le (by omega) (by omega)

open Lean Meta Elab Tactic in
/-- Name the first hypothesis whose type has this head constant. It compares
names only, so it does not unfold the large numbers of the bounds. -/
elab "name_first " h:ident " of " c:ident : tactic => withMainContext do
  let n ← realizeGlobalConstNoOverload c
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← instantiateMVars d.type).consumeMData.isAppOf n then
      let g ← (← getMainGoal).rename d.fvarId h.getId
      replaceMainGoal [g]
      return
  throwError "no such hypothesis"

theorem lt_bound {a b : Int64} (h : a < b) : a.toInt < b.toInt := Int64.lt_iff_toInt_lt.mp h

theorem get_eq (t : GoString) (k : Nat) : t.toSlice.data[k]! = t.data.toList[k]! := by
  simp only [GoString.toSlice, getElem!_def, Array.getElem?_toList]

open Lean Meta Elab Tactic in
/-- For each hypothesis `a < b` on `Int64`, add `a.toInt < b.toInt`,
and for `0 < i` the value of `(i - 1).toInt`. -/
elab "lt_facts" : tactic => withMainContext do
  for d in ← getLCtx do
    let t := (← instantiateMVars d.type).consumeMData
    if !d.isImplementationDetail && t.isAppOfArity ``LT.lt 4 && t.getAppArgs[0]!.isConstOf ``Int64 then
      let g ← getMainGoal
      let p ← mkAppM ``lt_bound #[d.toExpr]
      let (_, g) ← (← g.assert `hltf (← inferType p) p).intro1P
      replaceMainGoal [g]
      if t.getAppArgs[2]!.nat? == some 0 then
        let p ← mkAppM ``istep' #[d.toExpr]
        let (_, g) ← (← (← getMainGoal).assert `hprev (← inferType p) p).intro1P
        replaceMainGoal [g]

open Lean Meta Elab Tactic in
/-- Fails if the goal does not have this head constant. -/
elab "goal_is " c:ident : tactic => withMainContext do
  let n ← realizeGlobalConstNoOverload c
  unless (← instantiateMVars (← getMainTarget)).consumeMData.isAppOf n do throwError "another goal"

theorem len_eq (t : GoString) : t.toSlice.len.toInt = (t.data.size : Int) := Slice.toInt_len _
theorem lt_length {t : GoString} {i : Int64} (h0 : 0 ≤ i.toInt) (h : i.toInt < (t.data.size : Int)) :
    i.toInt.toNat < t.data.toList.length := by
  rw [Array.length_toList]; omega
theorem size_eq (t : GoString) : t.toSlice.data.size = t.data.size := rfl

open Lean Meta Elab Tactic in
/-- Fails if the goal does not have the byte 97, which is there only in the case of a capital letter. -/
elab "goal_is_cap" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless (t.find? fun e => e.nat? == some 97 && e.isAppOfArity ``OfNat.ofNat 3).isSome do throwError "no capital"

/-- The byte that the iteration writes is the lower case of the byte that it reads. -/
macro "sc_low" : tactic => `(tactic| first
  | (goal_is_cap; rw [← get_eq]; exact capv _ (by assumption))
  | (fail_if_success goal_is_cap
     rw [← get_eq]; exact ncapv _ (by assumption)))
macro "sc_ok" : tactic => `(tactic| first
  | (goal_is_cap; exact capok _ (by assumption))
  | (fail_if_success goal_is_cap
     first
     | exact ncapok _ (by assumption) (by assumption)
     | exact ncapok2 _ _ _ _ (by assumption) (by assumption)))
macro "sc_sep" : tactic => `(tactic| first
  | (rw [← get_eq]; exact ncapsep _ (by assumption))
  | (rw [← get_eq]; exact capsep _ (by assumption) (by assumption)))

/-- One condition of the loop. -/
macro "sc_step" : tactic => `(tactic| (
  name_first hm of Lean.Order.meet
  simp only [Variant.evalsTo_ofMeasure, Lean.Order.meet_prop_eq_and, Lean.Order.CompleteLattice.ofProp_prop_eq,
    Std.builderString_data, len_eq, size_eq, Assertion.NondetFun.evalsTo_pure] at hm
  obtain ⟨hmb, ⟨h0, h1⟩, hx, hz, hrest⟩ := hm
  name_first hlt of LT.lt
  have hst := istep hlt
  have hlt2 := lt_bound hlt
  rw [len_eq] at hlt2
  first
  | (goal_is Eq; exact (len_eq _).symm)
  | (goal_is Q
     simp only [*, Array.toList_push]
     have hk := lt_length h0 hlt2
     repeat apply Q95
     first
     | (refine Qchar h0 hst hk ?_ ?_ ?_
        · sc_low
        · sc_ok
        · repeat apply Q95
          exact hrest.1)
     | (refine Qsep h0 hst hk ?_ hrest.1
        sc_sep))
  | (goal_is Variant.EvalsBelow
     simp only [Variant.evalsBelow_ofMeasure_nat, len_eq, Lean.Order.CompleteLattice.ofProp_prop_eq]
     try dsimp only at *
     try simp only [Go2Lean.natCast_eq_cast] at *
     try omega
     done)
  | (lt_facts
     try dsimp only at *
     try simp only [Go2Lean.natCast_eq_cast, Std.builderString_data, len_eq, size_eq, GoString.toInt_len, GoString.size, show Int64.toInt 0 = 0 from rfl] at *
     try omega
     done)))

/-- The index when the loop has ended. -/
theorem exit_eq {t : GoString} {i : Int64} (h1 : i.toInt ≤ t.toSlice.len.toInt) (h2 : ¬i < t.toSlice.len) :
    i = t.len := by
  rw [Int64.lt_iff_toInt_lt] at h2
  have h3 : t.len.toInt = t.toSlice.len.toInt := by rw [len_eq]; exact GoString.toInt_len _
  exact Int64.toInt_inj.mp (by omega)

/-- The condition of `Grow`. The bound has a name, `N`: Lean can unfold the number itself, and that takes minutes. -/
theorem grow_ok {t : GoString} {n : Nat} {N : Int} (hN : N = 549755813888) (h : (n : Int) ≤ N) (ht : t.data.size ≤ n) :
    0 ≤ (t.len + 2).toInt ∧ (t.len + 2).toInt < 1099511627776 := by
  have hl : t.len.toInt = (t.data.size : Int) := GoString.toInt_len t
  rw [Int64.toInt_add, show Int64.toInt 2 = 2 from rfl, hl, Int.bmod_eq_of_le (by omega) (by omega)]
  omega

set_option maxHeartbeats 4000000 in
theorem snakeLoop_ok (s : GoString) (N : Int) (hN : N = 549755813888) : ⦃ (s.size : Int) ≤ N ⦄ snakeLoop s ⦃ fun r => Q (Strings.trimSpace s).data.toList r.data.toList (Strings.trimSpace s).len ⦄ := by
  have hts := Strings.trimSpace_size s
  simp only [snakeLoop, Bool.and_false, Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_true, Std.stringsContainsAny, noany, ne_eq, not_true_eq_false, false_and, pure_bind, ite_true]
  vcgen
  case vc1 => exact (grow_ok hN ‹_› hts).1
  case vc2 => exact (grow_ok hN ‹_› hts).2
  all_goals try (sc_step; done)
  case vc3 => decide
  case vc4 => rw [len_eq]; exact Int.natCast_nonneg _
  case vc6 => decide
  case vc7 => exact ⟨rfl, rfl⟩
  case vc8 =>
    name_first h of And
    obtain ⟨⟨h0, h1⟩, _, _, hQ, hd⟩ := h
    dsimp only at h0 h1 hQ hd
    exact exit_eq h1 (hd rfl) ▸ hQ
  all_goals first
    | exact (len_eq _).symm
    | skip
  all_goals
    name_first hm of Lean.Order.meet
    simp only [Lean.Order.meet_prop_eq_and] at hm
    obtain ⟨_, ⟨h0, h1⟩, hx, hz, hQ, _⟩ := hm
    first
    | exact h0
    | exact h1
    | exact hx
    | exact hz
    | exact hQ
    | assumption

/-! ## The contracts -/

set_option maxHeartbeats 40000000 in
theorem sd_ok (s : GoString) (d : UInt8) (ig : GoString) (sc : Bool) (N : Int) (hN : N = 549755813888) :
    ⦃ (s.size : Int) ≤ N ⦄ ToScreamingDelimited s d ig sc ⦃ fun _ => True ⦄ := by
  have hts := Strings.trimSpace_size s
  simp only [ToScreamingDelimited, Std.stringsContainsAny, pure_bind]
  vcgen
  case vc1 => exact (grow_ok hN ‹_› hts).1
  case vc2 => exact (grow_ok hN ‹_› hts).2
  all_goals try (sc_step; done)
  all_goals try (name_first hq of And; have hq2 := hq.2; sc_step; done)
  case vc3 => decide
  case vc4 => rw [len_eq]; exact Int.natCast_nonneg _
  all_goals first
    | exact (len_eq _).symm
    | decide
    | (name_first hm of Lean.Order.meet
       simp only [Lean.Order.meet_prop_eq_and] at hm
       obtain ⟨_, ⟨h0, h1⟩, hx, hz, _⟩ := hm
       first
       | exact h0
       | exact h1
       | exact hx
       | exact hz
       | assumption)

theorem ToScreamingDelimited.correct : ToScreamingDelimited.spec := fun s d ig sc => sd_ok s d ig sc _ rfl
go_spec ToScreamingDelimited.correct
theorem ToDelimited.correct : ToDelimited.spec := by go_verify [ToDelimited]
go_spec ToDelimited.correct
theorem ToSnake.correct : ToSnake.spec := by go_verify [ToSnake]
go_spec ToSnake.correct
theorem ToSnakeWithIgnore.correct : ToSnakeWithIgnore.spec := by go_verify [ToSnakeWithIgnore]
go_spec ToSnakeWithIgnore.correct
theorem ToScreamingSnake.correct : ToScreamingSnake.spec := by go_verify [ToScreamingSnake]
go_spec ToScreamingSnake.correct
theorem ToKebab.correct : ToKebab.spec := by go_verify [ToKebab]
go_spec ToKebab.correct
theorem ToScreamingKebab.correct : ToScreamingKebab.spec := by go_verify [ToScreamingKebab]
go_spec ToScreamingKebab.correct

/-! ## The headline theorems -/

/-- **Headline theorem 1.** `ToSnake` never panics and always ends, on a string of at most 2^39 bytes. -/
theorem ToSnake_returns (s : GoString) (h : s.size ≤ 2 ^ 39) : ∃ r, ToSnake s = .ok r := by
  obtain ⟨r, hr, _⟩ := GoM.ok_of_triple (snakeLoop_ok s _ rfl) (by omega)
  exact ⟨r, by simp [ToSnake, ToDelimited, snakeLoop_eq, hr]⟩

/-- **Headline theorem 2.** `ToSnake` changes only the case and the separators. The result has no ASCII
capital letter, no space, no `-` and no `.`. Without its separators, it is `strings.TrimSpace(s)`
without its separators and with its ASCII capital letters in lower case (`core`). -/
theorem ToSnake_changes (s r : GoString) (h : s.size ≤ 2 ^ 39) (hr : ToSnake s = .ok r) :
    (∀ c ∈ r.data.toList, ¬(65 ≤ c ∧ c ≤ 90) ∧ c ≠ 32 ∧ c ≠ 45 ∧ c ≠ 46) ∧
      r.data.toList.filter (!isSep ·) = core (Strings.trimSpace s).data.toList := by
  obtain ⟨r', hr', hc, ho⟩ := GoM.ok_of_triple (snakeLoop_ok s _ rfl) (by omega)
  have : r' = r := by
    have h2 : ToSnake s = .ok r' := by simp [ToSnake, ToDelimited, snakeLoop_eq, hr']
    rw [h2] at hr; exact Except.ok.inj hr
  subst this
  have hno : ∀ c ∈ r'.data.toList, ¬(65 ≤ c ∧ c ≤ 90) ∧ c ≠ 32 ∧ c ≠ 45 ∧ c ≠ 46 := by
    intro c hcm
    have := List.all_eq_true.mp ho c hcm
    simpa [okc, Classical.or_iff_not_imp_left, and_assoc] using this
  refine ⟨hno, ?_⟩
  have h3 : (Strings.trimSpace s).data.toList.take (Strings.trimSpace s).len.toInt.toNat = (Strings.trimSpace s).data.toList := by
    rw [show (Strings.trimSpace s).len.toInt = ((Strings.trimSpace s).data.size : Int) from GoString.toInt_len _]
    exact List.take_of_length_le (by simp)
  rw [h3] at hc
  rw [← hc, core]
  symm
  rw [List.map_congr_left (g := id), List.map_id]
  intro c hcm
  have := (hno c (List.mem_filter.mp hcm |>.1)).1
  simp [low, this]
end strcase
