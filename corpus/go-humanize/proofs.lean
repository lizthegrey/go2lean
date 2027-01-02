/-
Proofs of the contracts of package humanize, and the headline theorems of the
go2lean corpus (`corpus/go-humanize`): `ParseBytes.correct` and
`parseBytes_whole`.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import humanize_gen

open Go2Lean Std.WP

namespace humanize

theorem logn.correct : logn.spec := by
  intro n b
  go_verify [logn]
go_spec logn.correct

/-! ## `ParseBytes` -/

/-- `ParseBytes` does not panic on a string of at most 2^60 bytes, and it ends. -/
theorem ParseBytes.correct : ParseBytes.spec := by
  intro s
  go_verify [ParseBytes]
go_spec ParseBytes.correct

/-- The invariant of a loop is an annotation: another one gives the same
program. -/
theorem inv_swap {β : Type} (l : Lean.Loop) (init : β) (f : Unit → β → GoM (ForInStep β))
    (I J : Bool → β → Prop) (m : β → Nat) :
    Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk I) m =
      Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk J) m := rfl

/-! ### An ASCII string has one rune for each byte -/

theorem runesFrom_ascii (b : Array UInt8) (h : ∀ j (hj : j < b.size), b[j].toNat < 128) (i : Nat) :
    GoString.runesFrom b i =
      (List.range' i (b.size - i)).map fun j => (j, Int32.ofNat (b[j]!).toNat) := by
  rw [GoString.runesFrom]
  split
  · rename_i hi
    have hd := GoString.decodeAt_ascii b i hi (h i hi)
    rw [hd]
    show _ :: GoString.runesFrom b (i + 1) = _
    rw [runesFrom_ascii b h (i + 1), show b.size - i = (b.size - (i + 1)) + 1 by omega,
      List.range'_succ, List.map_cons, getElem!_pos b i hi]
  · rename_i hi
    rw [show b.size - i = 0 by omega]; rfl
termination_by b.size - i

theorem runeSlice_ascii (s : GoString) (h : ∀ j (hj : j < s.data.size), s.data[j].toNat < 128) :
    s.runeSlice.data.size = s.data.size ∧
      ∀ j < s.data.size, (s.runeSlice.data[j]!).2 = Int32.ofNat (s.data[j]!).toNat := by
  have e : s.runes = (List.range' 0 s.data.size).map
      fun j => (Int64.ofNat j, Int32.ofNat (s.data[j]!).toNat) := by
    unfold GoString.runes
    rw [runesFrom_ascii s.data h 0, List.map_map]; rfl
  constructor
  · show s.runes.toArray.size = _
    rw [e]; simp
  · intro j hj
    show (s.runes.toArray[j]!).2 = _
    rw [e]; simp [hj]

/-- `s` is the digits `d` and then `t`, which does not start with a character of
a number. -/
structure Split (s : GoString) (d t : List UInt8) : Prop where
  eq : s.data.toList = d ++ t
  digits : ∀ c ∈ d, 48 ≤ c.toNat ∧ c.toNat ≤ 57
  ascii : ∀ c ∈ t, c.toNat < 128
  stop : ∀ c, t.head? = some c → ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∧ c.toNat ≠ 46 ∧ c.toNat ≠ 44

theorem Split.size {s d t} (h : Split s d t) : s.data.size = d.length + t.length := by
  rw [← Array.length_toList, h.eq, List.length_append]

theorem Split.get {s d t} (h : Split s d t) {j : Nat} (hj : j < s.data.size) :
    s.data[j]! ∈ d ++ t := by
  rw [getElem!_pos s.data j hj, ← h.eq]; simp

theorem Split.all {s d t} (h : Split s d t) (j : Nat) (hj : j < s.data.size) :
    s.data[j].toNat < 128 := by
  have := h.get hj
  rw [getElem!_pos s.data j hj] at this
  rcases List.mem_append.mp this with m | m
  · have := h.digits _ m; omega
  · exact h.ascii _ m

theorem Split.rune {s d t} (h : Split s d t) {i : Int64} (h0 : 0 ≤ i.toInt)
    (hi : i.toInt < (s.data.size : Int)) :
    ∃ c : UInt8, s.data[i.toInt.toNat]! = c ∧ c.toNat < 128 ∧
      ((s.runeSlice.data[i.toInt.toNat]!).2).toInt = c.toNat ∧
      (i.toInt < d.length → 48 ≤ c.toNat ∧ c.toNat ≤ 57) ∧
      (i.toInt = d.length → ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∧ c.toNat ≠ 46 ∧ c.toNat ≠ 44) := by
  have hj : i.toInt.toNat < s.data.size := by omega
  have all := h.all
  have hc : (s.data[i.toInt.toNat]!).toNat < 128 := by rw [getElem!_pos s.data _ hj]; exact all _ hj
  have hget : s.data[i.toInt.toNat]! = (d ++ t)[i.toInt.toNat]'(by rw [← h.eq]; simpa using hj) := by
    rw [getElem!_pos s.data _ hj, ← Array.getElem_toList]; congr 1; exact h.eq
  refine ⟨_, rfl, hc, ?_, fun hd => ?_, fun hd => ?_⟩
  · rw [(runeSlice_ascii s all).2 _ hj, Int32.toInt_ofNat_of_lt (by omega)]
  · rw [hget, List.getElem_append_left (by omega)]; exact h.digits _ (List.getElem_mem _)
  · apply h.stop
    have hd' : i.toInt.toNat = d.length := by omega
    have := h.size
    rw [hget, List.getElem_append_right (by omega), List.head?_eq_getElem?]
    simp [hd']

/-- The error of a value that does not fit in 64 bits. -/
def tooLarge (s : GoString) : Option Go2Lean.Err :=
  errorf (GoString.ofList [116, 111, 111, 32, 108, 97, 114, 103, 101, 58, 32, 37, 118]) [fmtArg "string" s]

theorem toInt_succ {i : Int64} {n : Nat} (h0 : 0 ≤ i.toInt) (h : i.toInt < (n : Int)) (hn : n < 2 ^ 63) :
    (i + 1).toInt = i.toInt + 1 := by
  rw [Int64.toInt_add, show (1 : Int64).toInt = 1 from rfl]
  apply Int.bmod_eq_of_le <;> omega

theorem len_toInt {α : Type} (s : Slice α) : s.len.toInt = (s.data.size : Int) := by go_norm

theorem eq46 (r : Int32) : r = 46 ↔ r.toInt = 46 := by rw [← Int32.toInt_inj]; rfl
theorem eq44 (r : Int32) : r = 44 ↔ r.toInt = 44 := by rw [← Int32.toInt_inj]; rfl

/-- One turn of the loop at the rune `r`: it stops at the end of the digits, and
no digit is a comma. -/
theorem Split.turn {s d t} (h : Split s d t) {i j : Int64} {r : Int32} {dig : Bool}
    (h0 : 0 ≤ i.toInt) (hi : i.toInt < (s.data.size : Int)) (hle : i.toInt ≤ (d.length : Int))
    (hp : (j, r) = s.runeSlice.data[i.toInt.toNat]!)
    (hdig : r.toInt ≤ 255 → (dig = true ↔ 48 ≤ r.toInt ∧ r.toInt ≤ 57)) :
    ((!(dig || decide (r = 46) || decide (r = 44))) = true → i.toInt = d.length) ∧
      (¬ (!(dig || decide (r = 46) || decide (r = 44))) = true → i.toInt < d.length ∧ ¬ r = 44) := by
  obtain ⟨c, -, hc, hr, h1, h2⟩ := h.rune h0 hi
  rw [← hp] at hr
  replace hr : r.toInt = (c.toNat : Int) := hr
  have hdig := hdig (by omega)
  have key : (dig || decide (r = 46) || decide (r = 44)) = true ↔
      (48 ≤ r.toInt ∧ r.toInt ≤ 57) ∨ r.toInt = 46 ∨ r.toInt = 44 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, hdig, eq46, eq44, or_assoc]
  rw [Bool.not_eq_true', ← Bool.not_eq_true, key, eq44]
  by_cases hd : i.toInt < d.length
  · have := h1 hd
    exact ⟨fun h => absurd (Or.inl (by omega)) h, fun _ => ⟨hd, by omega⟩⟩
  · have := h2 (by omega)
    exact ⟨fun _ => by omega, fun h => absurd (by omega) h⟩

theorem slice_eq (s g : GoString) (i j : Int64) (h : 0 ≤ i.toInt ∧ i.toInt ≤ j.toInt ∧ j.toInt ≤ (s.data.size : Int))
    (hg : g.data.toList = (s.data.toList.take j.toInt.toNat).drop i.toInt.toNat) :
    s.slice i j = pure g := by
  have h' : 0 ≤ i.toInt ∧ i.toInt ≤ j.toInt ∧ j.toInt ≤ (s.size : Int) := h
  unfold GoString.slice
  rw [ite_eq_left h']
  congr 1
  apply GoString.ext'
  rw [hg]
  simp [Array.toList_extract, List.extract_eq_drop_take, List.drop_take]

theorem no_point (u : UInt64) :
    Std.stringsContainsRune (Strconv.formatUint u 10) 46 = pure false := by
  obtain ⟨x, hx, -, h⟩ := GoM.ok_of_triple (Std.stringsContainsRune_spec (Strconv.formatUint u 10) 46) trivial
  rw [hx]
  cases x with
  | false => rfl
  | true =>
    exfalso
    have d := (Strconv.decimal_formatUint u).2.2.1
    generalize Strconv.formatUint u 10 = s at *
    have hd : ∀ j (hj : j < s.data.size), 48 ≤ s.data[j].toNat ∧ s.data[j].toNat ≤ 57 :=
      fun j hj => d _ (by simp)
    obtain ⟨e, he⟩ := h.mp rfl
    unfold GoString.runes at he
    rw [runesFrom_ascii s.data (fun j hj => by have := hd j hj; omega) 0] at he
    simp only [List.map_map, List.mem_map, List.mem_range'_1] at he
    obtain ⟨j, hj, he⟩ := he
    have h46 := congrArg Prod.snd he
    have hj' : j < s.data.size := by omega
    have := hd j hj'
    simp only [Function.comp_apply, getElem!_pos s.data j hj'] at h46
    rw [eq46, Int32.toInt_ofNat_of_lt (by omega)] at h46
    omega

theorem parse_split (s : GoString) (u m : UInt64) (t : List UInt8) (key : GoString)
    (h : Split s (Strconv.formatUint u 10).data.toList t)
    (ht : t.length ≤ 100)
    (hkey : ∀ g : GoString, g.data.toList = t → Strings.toLower (Strings.trimSpace g) = key)
    (hhas : bytesSizeTable.has key = true) (hfind : bytesSizeTable.find key = m) :
    ParseBytes s = if u.toNat * m.toNat < 2 ^ 64 then pure (u * m, none)
      else pure (0, tooLarge s) := by
  have hz := h.size
  have hlt := s.size_lt
  have hr := fun i => h.rune (i := i)
  have hn := (runeSlice_ascii s h.all).1
  generalize hd : (Strconv.formatUint u 10).data.toList = d at *
  unfold ParseBytes
  simp only [inv_swap _ _ _ _ (fun done (q : Int64 × Bool × Int64) =>
    0 ≤ q.2.2.toInt ∧ q.2.2.toInt ≤ (s.data.size : Int) ∧ q.2.1 = false ∧
      (done = false → q.1 = q.2.2 ∧ q.2.2.toInt ≤ (d.length : Int)) ∧
      (done = true → q.1.toInt = (d.length : Int)))]
  generalize hL : (Gadget.forInLoopWithInvariantAndVariant _ _ _ _ _ : GoM (Int64 × Bool × Int64)) = L
  have key : ⦃ True ⦄ L ⦃ fun q => q.1.toInt = (d.length : Int) ∧ q.2.1 = false ⦄ := by
    rw [← hL]
    vcgen
    all_goals clear hL hkey hhas hfind
    all_goals simp only [Variant.evalsTo_ofMeasure, Variant.evalsBelow_ofMeasure_nat,
      Lean.Order.meet_prop_eq_and, Assertion.NondetFun.evalsTo_pure,
      Lean.Order.CompleteLattice.ofProp_prop_eq, Int64.lt_iff_toInt_lt, len_toInt, hn, Go2Lean.natCast_eq_cast,
      forall_const, true_implies, reduceCtorEq, false_implies, and_true,
      show (0 : Int64).toInt = 0 from rfl] at *
    case vc6 => rename_i inv _; exact inv.2.1
    case vc7 => rename_i hi; exact hi
    case vc24 => rename_i inv _; exact inv.2.1
    case vc25 => rename_i inv _; exact inv.2.2.1
    case vc26 => rename_i inv _; exact inv.2.2.2.1
    case vc27 =>
      rename_i inv hi
      obtain ⟨-, h0, h1, -, h2, h3⟩ := inv
      rw [h2]
      omega
    all_goals try omega
    case vc5 => rename_i inv; exact inv.2.2.1
    case vc8 | vc9 | vc10 | vc11 =>
      rename_i _ _ i _ _ r hp dig hdig hb inv hi
      obtain ⟨hm, h0, -, hc, he, hle⟩ := inv
      have e := toInt_succ h0 hi hlt
      have := (h.turn h0 hi hle hp hdig).1 hb
      first | omega | exact hc | (rw [he]; exact this)
    all_goals
      rename_i _ _ i _ _ r hp dig hdig hb h44 inv hi
      obtain ⟨hm, h0, -, hc, he, hle⟩ := inv
      have e := toInt_succ h0 hi hlt
      have := (h.turn h0 hi hle hp hdig).2 hb
      first | omega | exact hc | exact absurd h44 this.2 | rw [he]
  obtain ⟨⟨k, hc, i⟩, he, hk, hc'⟩ := GoM.ok_of_triple key trivial
  replace hk : k.toInt = (d.length : Int) := hk
  replace hc' : hc = false := hc'
  subst hc'
  have dec := Strconv.decimal_formatUint u
  have num : s.slice 0 k = pure (Strconv.formatUint u 10) := by
    have z : (0 : Int64).toInt = 0 := rfl
    refine slice_eq _ _ _ _ (by omega) ?_
    rw [hd, h.eq, hk, z]; simp
  obtain ⟨g, hg, hgs⟩ : ∃ g : GoString, g.data.toList = t ∧ g.data.size = t.length :=
    ⟨GoString.ofBytes t, GoString.ofBytes_data (by omega), by
      rw [← Array.length_toList, GoString.ofBytes_data (by omega)]⟩
  have rest : s.slice k s.len = pure g := by
    have l : s.len.toInt = (s.data.size : Int) := GoString.toInt_len s
    refine slice_eq _ _ _ _ (by omega) ?_
    rw [hg, l, hk, h.eq, List.take_of_length_le (by rw [List.length_append]; omega)]; simp
  have low : Std.stringsToLower (Strings.trimSpace g) = pure (Strings.toLower (Strings.trimSpace g)) := by
    unfold Std.stringsToLower
    rw [ite_eq_left]
    apply Strings.caseFits_of_size
    have := Strings.trimSpace_size g
    have : g.size = g.data.size := rfl
    omega
  have float := Std.strconvParseFloat_decimal _ dec.1 dec.2.1 dec.2.2.1
  have uint : Std.strconvParseUint (Strconv.formatUint u 10) 10 64 = pure (u, none) :=
    congrArg pure dec.2.2.2
  have trim : Std.stringsTrimSpace g = pure (Strings.trimSpace g) := rfl
  have dot := no_point u
  have mul := Bits.Mul64_eq u m
  have fits := Bits.Mul64_high_zero_iff u m _ _ mul
  rw [he]
  simp only [bind, Except.bind, pure, Except.pure] at num rest low uint trim dot mul ⊢
  simp only [num, rest, float, uint, trim, low, dot, hkey g hg, hhas, hfind, mul,
    Option.isSome_none, Option.isNone_none, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, fits]
  split <;> rfl

/-- A name of a unit, in bytes. -/
def ascii (s : String) : List UInt8 := s.toList.map fun c => UInt8.ofNat c.toNat

/-- The names of `bytesSizeTable`, and then the names that `Bytes` and `IBytes`
print, each with its number of bytes. -/
def units : List (String × UInt64) := [
  ("", 1), ("b", 1),
  ("k", 1000), ("kb", 1000), ("ki", 1024), ("kib", 1024),
  ("m", 1000 ^ 2), ("mb", 1000 ^ 2), ("mi", 1024 ^ 2), ("mib", 1024 ^ 2),
  ("g", 1000 ^ 3), ("gb", 1000 ^ 3), ("gi", 1024 ^ 3), ("gib", 1024 ^ 3),
  ("t", 1000 ^ 4), ("tb", 1000 ^ 4), ("ti", 1024 ^ 4), ("tib", 1024 ^ 4),
  ("p", 1000 ^ 5), ("pb", 1000 ^ 5), ("pi", 1024 ^ 5), ("pib", 1024 ^ 5),
  ("e", 1000 ^ 6), ("eb", 1000 ^ 6), ("ei", 1024 ^ 6), ("eib", 1024 ^ 6),
  ("B", 1), ("kB", 1000), ("MB", 1000 ^ 2), ("GB", 1000 ^ 3), ("TB", 1000 ^ 4),
  ("PB", 1000 ^ 5), ("EB", 1000 ^ 6),
  ("KiB", 1024), ("MiB", 1024 ^ 2), ("GiB", 1024 ^ 3), ("TiB", 1024 ^ 4),
  ("PiB", 1024 ^ 5), ("EiB", 1024 ^ 6)]

/-- `units` has each name of the table of the package. -/
theorem units_table : bytesSizeTable.size = 26 ∧
    (units.take 26).all (fun p => bytesSizeTable.get? (GoString.ofBytes (ascii p.1)) == some p.2) = true ∧
    ((units.take 26).map (·.1)).Nodup := by
  decide +kernel

/-- `parse_split` can use the text `t` for a unit of `m` bytes. -/
def Good (t : List UInt8) (m : UInt64) : Prop :=
  let key := Strings.toLower (Strings.trimSpace (GoString.ofBytes t))
  t.length ≤ 100 ∧ (∀ c ∈ t, c.toNat < 128) ∧
    (∀ c ∈ t.head?, ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∧ c.toNat ≠ 46 ∧ c.toNat ≠ 44) ∧
    bytesSizeTable.has key = true ∧ bytesSizeTable.find key = m

instance (t : List UInt8) (m : UInt64) : Decidable (Good t m) := by unfold Good; infer_instance

theorem units_good : ∀ p ∈ units, Good (ascii p.1) p.2 ∧ Good (ascii " " ++ ascii p.1) p.2 := by
  decide +kernel

/-- `ParseBytes` round-trips on whole units: the decimal text of `u`, nothing or
one space, and the name of a unit of `m` bytes give `u * m`, or the error "too
large" if `u * m` does not fit in 64 bits. -/
theorem parseBytes_whole (s : GoString) (u m : UInt64) (space name : String)
    (hspace : space = "" ∨ space = " ") (hunit : (name, m) ∈ units)
    (hs : s.data.toList = (Strconv.formatUint u 10).data.toList ++ ascii space ++ ascii name) :
    ParseBytes s = if u.toNat * m.toNat < 2 ^ 64 then pure (u * m, none)
      else pure (0, tooLarge s) := by
  have good : Good (ascii space ++ ascii name) m := by
    rcases hspace with rfl | rfl
    · exact (units_good _ hunit).1
    · exact (units_good _ hunit).2
  rw [List.append_assoc] at hs
  generalize ascii space ++ ascii name = t at *
  obtain ⟨h1, h2, h3, h4, h5⟩ := good
  refine parse_split s u m t _ ⟨hs, (Strconv.decimal_formatUint u).2.2.1, h2, fun c hc => h3 c hc⟩
    h1 (fun g hg => ?_) h4 h5
  have : g = GoString.ofBytes t := GoString.ext' (by rw [hg, GoString.ofBytes_data (by omega)])
  rw [this]

/-- The error of `parseBytes_whole` is not nil. -/
theorem tooLarge_ne_nil (s : GoString) : (tooLarge s).isSome = true := by
  unfold tooLarge; simp

/-! ## The other functions -/

theorem index_le (s sub : GoString) :
    ⦃ True ⦄ Std.stringsIndex s sub ⦃ fun r => r.toInt < 0 ∨ r.toInt ≤ (s.data.size : Int) ⦄ := by
  apply Std.triple_of; intro _
  refine ⟨_, rfl, ?_⟩
  by_cases h : 0 ≤ (Strings.indexGo s sub).toInt
  · have := ((Strings.indexGo_isFirstIndex s sub).found h).1
    simp only [Array.length_toList] at this
    exact .inr (by omega)
  · exact .inl (by omega)

theorem itoa_size (i : Int64) :
    ⦃ True ⦄ Std.strconvItoa i ⦃ fun r => r.data.size ≤ 20 ⦄ := by
  apply Std.triple_of; intro _
  refine ⟨_, rfl, ?_⟩
  have h : (Strconv.natDigits i.toInt.natAbs).length ≤ 19 := by
    rw [Strconv.natDigits_length_le_iff _ _ (by decide)]
    have := i.le_toInt; have := i.toInt_lt
    have : (2 : Nat) ^ 63 < 10 ^ 19 := by decide
    omega
  rw [← Array.length_toList, Strconv.itoa_data]
  split
  · rw [List.length_cons]; omega
  · omega

theorem stripTrailingDigits.correct : stripTrailingDigits.spec := by
  intro s digits
  vcgen [stripTrailingDigits, index_le, -Std.stringsIndex_spec]
  all_goals go_zeta
  go_vcs
go_spec stripTrailingDigits.correct

theorem ParseComma.correct : ParseComma.spec := by
  intro s
  go_verify [ParseComma]
go_spec ParseComma.correct

theorem ParseCommaf.correct : ParseCommaf.spec := by
  intro s
  go_verify [ParseCommaf]
go_spec ParseCommaf.correct

theorem Ordinal.correct : Ordinal.spec := by
  intro x
  vcgen [Ordinal, itoa_size, -Std.strconvItoa_spec]
  all_goals go_zeta
  go_vcs
go_spec Ordinal.correct

-- Many conditions: more time than the default.
set_option maxHeartbeats 2000000 in
theorem CustomRelTime.correct : CustomRelTime.spec := by
  intro a b albl blbl magnitudes
  go_verify [CustomRelTime]
go_spec CustomRelTime.correct

end humanize
