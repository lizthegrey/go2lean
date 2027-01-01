/-
Models of `slices.Collect` and `slices.Sorted` of `maps.Keys`, `maps.Values`
and `slices.Values` (issue #45). The translator takes these calls whole: a
sequence (`iter.Seq`) that is not the argument of `slices.Collect` or
`slices.Sorted` is an error (#68).

| Go | Model |
|---|---|
| `slices.Collect(maps.Keys(m))` | `Std.mapsKeysCollect`: the keys in the order of `range` |
| `slices.Collect(maps.Values(m))` | `Std.mapsValuesCollect`: the values in the order of `range` |
| `slices.Sorted(maps.Keys(m))` | `Std.mapsKeysSorted`: the keys, sorted |
| `slices.Sorted(maps.Values(m))` | `Std.mapsValuesSorted`: the values, sorted |
| `slices.SortedFunc(maps.Keys(m), cmp)` | `Std.mapsKeysSortedFunc`: the keys, sorted by `cmp` |
| `slices.SortedFunc(maps.Values(m), cmp)` | `Std.mapsValuesSortedFunc`: the values, sorted by `cmp` |
| `slices.SortedStableFunc` of `maps.Keys(m)` or `maps.Values(m)` | the same: the order of the map is not known, so neither is the order of equal elements |
| `slices.Collect(slices.Values(s))` | `Std.slicesClone` |
| `slices.Sorted(slices.Values(s))` | `Std.slicesSort` of the copy |
| `slices.SortedFunc(slices.Values(s), cmp)`, `slices.SortedStableFunc(…)` | `Std.slicesSortFunc`, `Std.slicesSortStableFunc` of the copy |

The order of `range` over a map (`GoMap.orderAt`) is a permutation of the
entries that the proofs do not know, and it is new for each call, as in Go. So
`Collect` and `SortedFunc` of a map are inputs (`GoIO`, issue #1578).
`slices.Sorted` does not depend on the order (`mapsKeysSorted_order`,
`mapsValuesSorted_order`), as `<` is a strict total order, so it is not an input.
-/
import Go2Lean.MapsFunc

open Std.WP

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Go2Lean

namespace Slice

variable {α : Type}

theorem at!_mem [Inhabited α] (r : Slice α) (i : Nat) (h : i < r.data.size) :
    r.at! i ∈ r.data.toList := by
  simp only [Slice.at!, getElem!_pos r.data i h]
  exact Array.mem_toList_iff.2 (Array.getElem_mem h)

theorem exists_at!_of_mem [Inhabited α] (r : Slice α) (x : α) (h : x ∈ r.data.toList) :
    ∃ i : Int, (0 ≤ i ∧ i < r.data.size) ∧ r.at! i.toNat = x := by
  obtain ⟨i, hi, hx⟩ := List.mem_iff_getElem.1 h
  simp only [Array.length_toList] at hi
  refine ⟨i, ⟨by omega, by omega⟩, ?_⟩
  simp only [Int.toNat_natCast, Slice.at!, getElem!_pos r.data i hi]
  simpa [Array.getElem_toList] using hx

theorem at!_ne_of_nodup [Inhabited α] (r : Slice α) (h : r.data.toList.Nodup) (i j : Int)
    (hij : (0 ≤ i ∧ i < j) ∧ j < r.data.size) : r.at! i.toNat ≠ r.at! j.toNat := by
  have hi : i.toNat < r.data.size := by omega
  have hj : j.toNat < r.data.size := by omega
  have := List.pairwise_iff_getElem.1 h i.toNat j.toNat (by simpa using hi) (by simpa using hj) (by omega)
  simpa [Slice.at!, getElem!_pos r.data i.toNat hi, getElem!_pos r.data j.toNat hj, Array.getElem_toList] using this

end Slice

namespace GoMap

variable {K V : Type} [DecidableEq K]

/-- The keys of the map in the order of `range`. -/
def keysSlice (t : Nat) (m : GoMap K V) : Slice K :=
  ⟨((m.orderAt t).1.map Prod.fst).toArray, by
    have := (m.orderAt t).2.length_eq
    have := m.size_lt
    simp only [List.size_toArray, List.length_map]; omega⟩

/-- The values of the map in the order of `range`. -/
def valuesSlice (t : Nat) (m : GoMap K V) : Slice V :=
  ⟨((m.orderAt t).1.map Prod.snd).toArray, by
    have := (m.orderAt t).2.length_eq
    have := m.size_lt
    simp only [List.size_toArray, List.length_map]; omega⟩

theorem keysSlice_perm (t : Nat) (m : GoMap K V) :
    (m.keysSlice t).data.toList.Perm (m.entries.map Prod.fst) := by
  simpa [keysSlice] using (m.orderAt t).2.map Prod.fst

theorem valuesSlice_perm (t : Nat) (m : GoMap K V) :
    (m.valuesSlice t).data.toList.Perm (m.entries.map Prod.snd) := by
  simpa [valuesSlice] using (m.orderAt t).2.map Prod.snd

theorem keysSlice_size (t : Nat) (m : GoMap K V) : (m.keysSlice t).data.size = m.size := by
  have := (keysSlice_perm t m).length_eq
  simpa [GoMap.size] using this

theorem valuesSlice_size (t : Nat) (m : GoMap K V) : (m.valuesSlice t).data.size = m.size := by
  have := (valuesSlice_perm t m).length_eq
  simpa [GoMap.size] using this

theorem keysSlice_nodup (t : Nat) (m : GoMap K V) : (m.keysSlice t).data.toList.Nodup :=
  (keysSlice_perm t m).nodup_iff.2 m.nodup

theorem mem_keysSlice (t : Nat) (m : GoMap K V) (k : K) : k ∈ (m.keysSlice t).data.toList ↔ m.has k = true := by
  rw [(keysSlice_perm t m).mem_iff, mem_keys_iff]

theorem mem_valuesSlice (t : Nat) (m : GoMap K V) (v : V) :
    v ∈ (m.valuesSlice t).data.toList ↔ ∃ k, m.get? k = some v := by
  rw [(valuesSlice_perm t m).mem_iff, List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨e.1, get?_of_mem m e he⟩
  · rintro ⟨k, hk⟩
    exact ⟨(k, v), mem_of_get? m k v hk, rfl⟩

end GoMap

namespace Std

variable {K V : Type} [DecidableEq K]

/-- Go `slices.Collect(maps.Keys(m))`: the keys in the order of `range`. -/
def mapsKeysCollect (m : GoMap K V) : GoIO (Slice K) := return m.keysSlice (← World.fresh)

/-- Go `slices.Collect(maps.Values(m))`: the values in the order of `range`. -/
def mapsValuesCollect (m : GoMap K V) : GoIO (Slice V) := return m.valuesSlice (← World.fresh)

/-- Go `slices.Sorted(maps.Keys(m))`. -/
def mapsKeysSorted [GoOrdered K] (m : GoMap K V) : GoM (Slice K) := slicesSort (m.keysSlice 0)

/-- `slices.Sorted(maps.Keys(m))` is the same for each order of the map. -/
theorem mapsKeysSorted_order [GoOrdered K] (t : Nat) (m : GoMap K V) :
    slicesSort (m.keysSlice t) = mapsKeysSorted m := by
  obtain ⟨hp, ho⟩ := (slicesSort_unique (m.keysSlice 0) _).1 rfl
  exact (slicesSort_unique (m.keysSlice t) _).2
    ⟨hp.trans ((GoMap.keysSlice_perm 0 m).trans (GoMap.keysSlice_perm t m).symm), ho⟩

/-- Go `slices.Sorted(maps.Values(m))`. -/
def mapsValuesSorted [GoOrdered V] (m : GoMap K V) : GoM (Slice V) := slicesSort (m.valuesSlice 0)

/-- `slices.Sorted(maps.Values(m))` is the same for each order of the map. -/
theorem mapsValuesSorted_order [GoOrdered V] (t : Nat) (m : GoMap K V) :
    slicesSort (m.valuesSlice t) = mapsValuesSorted m := by
  obtain ⟨hp, ho⟩ := (slicesSort_unique (m.valuesSlice 0) _).1 rfl
  exact (slicesSort_unique (m.valuesSlice t) _).2
    ⟨hp.trans ((GoMap.valuesSlice_perm 0 m).trans (GoMap.valuesSlice_perm t m).symm), ho⟩

/-- The keys: as many as the entries, each a key of the map, each key of the
map once. -/
@[simp, go_simp] def KeysSpec [Inhabited K] (m : GoMap K V) (r : Slice K) : Prop :=
  r.size = m.size ∧ r.data.toList.Perm (m.entries.map Prod.fst) ∧
    (∀ i : Int, 0 ≤ i ∧ i < r.size → m.has (r.at! i.toNat) = true) ∧
    (∀ k, m.has k = true → ∃ i : Int, (0 ≤ i ∧ i < r.size) ∧ r.at! i.toNat = k) ∧
    (∀ i j : Int, (0 ≤ i ∧ i < j) ∧ j < r.size → r.at! i.toNat ≠ r.at! j.toNat)

/-- The values: as many as the entries, each the value of a key, the value
of each key at an index. -/
@[simp, go_simp] def ValuesSpec [Inhabited V] (m : GoMap K V) (r : Slice V) : Prop :=
  r.size = m.size ∧ r.data.toList.Perm (m.entries.map Prod.snd) ∧
    (∀ i : Int, 0 ≤ i ∧ i < r.size → ∃ k, m.get? k = some (r.at! i.toNat)) ∧
    (∀ k v, m.get? k = some v → ∃ i : Int, (0 ≤ i ∧ i < r.size) ∧ r.at! i.toNat = v)

theorem keysSpec_of_perm [Inhabited K] (t : Nat) (m : GoMap K V) (r : Slice K)
    (hp : r.data.toList.Perm (m.keysSlice t).data.toList) : KeysSpec m r := by
  have hp' := hp.trans (GoMap.keysSlice_perm t m)
  have hsz : r.data.size = m.size := by
    have := hp.length_eq; simp only [Array.length_toList] at this; rw [this, GoMap.keysSlice_size]
  refine ⟨hsz, hp', fun i hi => ?_, fun k hk => ?_, fun i j hij => ?_⟩
  · have := Slice.at!_mem r i.toNat (by simp only [Slice.size] at hi; omega)
    rw [hp.mem_iff, GoMap.mem_keysSlice] at this
    exact this
  · exact Slice.exists_at!_of_mem r k (hp.mem_iff.2 ((GoMap.mem_keysSlice t m k).2 hk))
  · exact Slice.at!_ne_of_nodup r (hp.nodup_iff.2 (GoMap.keysSlice_nodup t m)) i j hij

theorem valuesSpec_of_perm [Inhabited V] (t : Nat) (m : GoMap K V) (r : Slice V)
    (hp : r.data.toList.Perm (m.valuesSlice t).data.toList) : ValuesSpec m r := by
  have hp' := hp.trans (GoMap.valuesSlice_perm t m)
  have hsz : r.data.size = m.size := by
    have := hp.length_eq; simp only [Array.length_toList] at this; rw [this, GoMap.valuesSlice_size]
  refine ⟨hsz, hp', fun i hi => ?_, fun k v hk => ?_⟩
  · have := Slice.at!_mem r i.toNat (by simp only [Slice.size] at hi; omega)
    rw [hp.mem_iff, GoMap.mem_valuesSlice] at this
    exact this
  · exact Slice.exists_at!_of_mem r v (hp.mem_iff.2 ((GoMap.mem_valuesSlice t m v).2 ⟨k, hk⟩))

@[spec] theorem mapsKeysCollect_spec [Inhabited K] (m : GoMap K V) :
    ⦃ fun _ => True ⦄ mapsKeysCollect m ⦃ fun r _ => KeysSpec m r ⦄ := by
  vcgen [mapsKeysCollect, World.fresh]
  exact keysSpec_of_perm _ m _ (List.Perm.refl _)

@[spec] theorem mapsValuesCollect_spec [Inhabited V] (m : GoMap K V) :
    ⦃ fun _ => True ⦄ mapsValuesCollect m ⦃ fun r _ => ValuesSpec m r ⦄ := by
  vcgen [mapsValuesCollect, World.fresh]
  exact valuesSpec_of_perm _ m _ (List.Perm.refl _)

@[spec] theorem mapsKeysSorted_spec [GoOrdered K] [Inhabited K] (m : GoMap K V) :
    ⦃ True ⦄ mapsKeysSorted m ⦃ fun r => KeysSpec m r ∧
      ∀ p q : Int, (0 ≤ p ∧ p < q) ∧ q < r.size → r.at! p.toNat < r.at! q.toNat ⦄ := by
  refine triple_of fun _ => ?_
  obtain ⟨r, hr, h1, h2, h3⟩ := GoM.ok_of_triple (slicesSort_spec (m.keysSlice 0)) trivial
  have hk := keysSpec_of_perm 0 m r h2
  refine ⟨r, hr, hk, fun p q hpq => ?_⟩
  have hle := h3 p q ⟨⟨hpq.1.1, by omega⟩, hpq.2⟩
  have hne := hk.2.2.2.2 p q hpq
  rcases GoOrdered.lt_total (r.at! p.toNat) (r.at! q.toNat) with h | h | h
  · exact h
  · exact absurd h hne
  · exact absurd h ((GoOrdered.le_iff _ _).1 hle)

@[spec] theorem mapsValuesSorted_spec [GoOrdered V] [Inhabited V] (m : GoMap K V) :
    ⦃ True ⦄ mapsValuesSorted m ⦃ fun r => ValuesSpec m r ∧
      ∀ p q : Int, (0 ≤ p ∧ p ≤ q) ∧ q < r.size → r.at! p.toNat ≤ r.at! q.toNat ⦄ := by
  refine triple_of fun _ => ?_
  obtain ⟨r, hr, h1, h2, h3⟩ := GoM.ok_of_triple (slicesSort_spec (m.valuesSlice 0)) trivial
  exact ⟨r, hr, valuesSpec_of_perm 0 m r h2, h3⟩

/-- Go `slices.SortedFunc(maps.Keys(m), cmp)` and `slices.SortedStableFunc`, at
the tick `t`. -/
def mapsKeysSortedFuncAt (t : Nat) (m : GoMap K V) (cmp : K → K → GoM GoInt) : GoM (Slice K) :=
  slicesSortFunc (m.keysSlice t) cmp

/-- Go `slices.SortedFunc(maps.Values(m), cmp)` and `slices.SortedStableFunc`, at
the tick `t`. -/
def mapsValuesSortedFuncAt (t : Nat) (m : GoMap K V) (cmp : V → V → GoM GoInt) : GoM (Slice V) :=
  slicesSortFunc (m.valuesSlice t) cmp

/-- The keys, sorted by `cmp` if `cmp(x, y) < 0` is a strict weak order. The
order of keys that `cmp` finds equal is not known. -/
@[spec] theorem mapsKeysSortedFuncAt_spec [Inhabited K] (t : Nat) (m : GoMap K V) (cmp : K → K → GoM GoInt) :
    ⦃ ∀ x y, m.has x = true → m.has y = true → (cmp x y).Returns ⦄ mapsKeysSortedFuncAt t m cmp
    ⦃ fun r => KeysSpec m r ∧
      (IsSWO (fun x y => (GoM.valueD (cmp x y) 0).toInt < 0) →
        ∀ p q : Int, (0 ≤ p ∧ p ≤ q) ∧ q < r.size →
          ¬ ((GoM.valueD (cmp (r.at! q.toNat) (r.at! p.toNat)) 0).toInt < 0)) ⦄ := by
  refine triple_of fun hp => ?_
  obtain ⟨r, hr, h1, h2, h3⟩ := GoM.ok_of_triple (slicesSortFunc_spec (m.keysSlice t) cmp)
    (fun x hx y hy => hp x y ((GoMap.mem_keysSlice t m x).1 hx) ((GoMap.mem_keysSlice t m y).1 hy))
  exact ⟨r, hr, keysSpec_of_perm t m r h2, h3⟩

/-- The values, sorted by `cmp` if `cmp(x, y) < 0` is a strict weak order. -/
@[spec] theorem mapsValuesSortedFuncAt_spec [Inhabited V] (t : Nat) (m : GoMap K V) (cmp : V → V → GoM GoInt) :
    ⦃ ∀ x y, (∃ k, m.get? k = some x) → (∃ k, m.get? k = some y) → (cmp x y).Returns ⦄
    mapsValuesSortedFuncAt t m cmp
    ⦃ fun r => ValuesSpec m r ∧
      (IsSWO (fun x y => (GoM.valueD (cmp x y) 0).toInt < 0) →
        ∀ p q : Int, (0 ≤ p ∧ p ≤ q) ∧ q < r.size →
          ¬ ((GoM.valueD (cmp (r.at! q.toNat) (r.at! p.toNat)) 0).toInt < 0)) ⦄ := by
  refine triple_of fun hp => ?_
  obtain ⟨r, hr, h1, h2, h3⟩ := GoM.ok_of_triple (slicesSortFunc_spec (m.valuesSlice t) cmp)
    (fun x hx y hy => hp x y ((GoMap.mem_valuesSlice t m x).1 hx) ((GoMap.mem_valuesSlice t m y).1 hy))
  exact ⟨r, hr, valuesSpec_of_perm t m r h2, h3⟩

/-- Go `slices.SortedFunc(maps.Keys(m), cmp)` and `slices.SortedStableFunc`: the
order of equal elements is new for each call, so it is an input. -/
def mapsKeysSortedFunc (m : GoMap K V) (cmp : K → K → GoM GoInt) : GoIO (Slice K) := do
  mapsKeysSortedFuncAt (← World.fresh) m cmp

/-- The keys, sorted by `cmp` if `cmp(x, y) < 0` is a strict weak order. -/
@[spec] theorem mapsKeysSortedFunc_spec [Inhabited K] (m : GoMap K V) (cmp : K → K → GoM GoInt) :
    ⦃ fun _ => ∀ x y, m.has x = true → m.has y = true → (cmp x y).Returns ⦄ mapsKeysSortedFunc m cmp
    ⦃ fun r _ => KeysSpec m r ∧
      (IsSWO (fun x y => (GoM.valueD (cmp x y) 0).toInt < 0) →
        ∀ p q : Int, (0 ≤ p ∧ p ≤ q) ∧ q < r.size →
          ¬ ((GoM.valueD (cmp (r.at! q.toNat) (r.at! p.toNat)) 0).toInt < 0)) ⦄ := by
  vcgen [mapsKeysSortedFunc, World.fresh]
  rename_i h _ _ h1 h2
  exact h _ _ h1 h2

/-- Go `slices.SortedFunc(maps.Values(m), cmp)` and `slices.SortedStableFunc`: the
order of equal elements is new for each call, so it is an input. -/
def mapsValuesSortedFunc (m : GoMap K V) (cmp : V → V → GoM GoInt) : GoIO (Slice V) := do
  mapsValuesSortedFuncAt (← World.fresh) m cmp

/-- The values, sorted by `cmp` if `cmp(x, y) < 0` is a strict weak order. -/
@[spec] theorem mapsValuesSortedFunc_spec [Inhabited V] (m : GoMap K V) (cmp : V → V → GoM GoInt) :
    ⦃ fun _ => ∀ x y, (∃ k, m.get? k = some x) → (∃ k, m.get? k = some y) → (cmp x y).Returns ⦄ mapsValuesSortedFunc m cmp
    ⦃ fun r _ => ValuesSpec m r ∧
      (IsSWO (fun x y => (GoM.valueD (cmp x y) 0).toInt < 0) →
        ∀ p q : Int, (0 ≤ p ∧ p ≤ q) ∧ q < r.size →
          ¬ ((GoM.valueD (cmp (r.at! q.toNat) (r.at! p.toNat)) 0).toInt < 0)) ⦄ := by
  vcgen [mapsValuesSortedFunc, World.fresh]
  rename_i h _ _ h1 h2
  exact h _ _ h1 h2

end Std

end Go2Lean
