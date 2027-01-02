/-
Proofs of the contracts of package simplelru.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import simplelru.simplelru_gen

open Go2Lean Std.WP

namespace simplelru

/-- A triple with `//lean:may_panic` from the runs that end with no panic. -/
theorem triple_run {σ α : Type} {x : HeapM σ α} {P : σ → Prop} {Q : α → σ → Prop}
    (H : ∀ h, P h → ∀ a h', x h = Except.ok (a, h') → Q a h') : ⦃ P ⦄ x ⦃ Q; fun _ => True ⦄ := by
  refine ⟨fun h hp => ?_⟩
  rw [StateT.wp_apply_eq]
  have := H h hp
  show (wp (x h) _ _)
  cases hx : x h with
  | ok p => exact this p.1 p.2 hx
  | error e => trivial

theorem ok_bind {σ α β : Type} {x : HeapM σ α} {f : α → HeapM σ β} {h h' : σ} {b : β}
    (H : (x >>= f) h = Except.ok (b, h')) : ∃ a h1, x h = Except.ok (a, h1) ∧ f a h1 = Except.ok (b, h') := by
  change (StateT.bind x f) h = _ at H
  unfold StateT.bind at H
  cases hx : x h with
  | ok p => exact ⟨p.1, p.2, rfl, by rw [hx] at H; exact H⟩
  | error e => rw [hx] at H; exact absurd H (by intro hh; cases hh)

theorem ok_load {σ α β : Type} [HasWorld σ] [HasStore σ α β] [RefTo α β] {p : Option (Ref α)} {h h' : σ} {b : β}
    (H : (Heap.load p : HeapM σ β) h = Except.ok (b, h')) : ∃ r, p = some r ∧ b = (HasStore.store h).read r ∧ h' = h := by
  cases p with
  | none => exact absurd H (by intro hh; cases hh)
  | some r => cases H; exact ⟨r, rfl, rfl, rfl⟩

theorem ok_modify {σ α β : Type} [HasStore σ α β] [RefTo α β] {p : Option (Ref α)} {f : β → β} {h h' : σ} {u : Unit}
    (H : (Heap.modify p (fun s => pure (f s)) : HeapM σ Unit) h = Except.ok (u, h')) :
    ∃ r, p = some r ∧ h' = HasStore.setStore h ((HasStore.store h).write r (f ((HasStore.store h).read r))) := by
  cases p with
  | none => exact absurd H (by intro hh; cases hh)
  | some r => cases H; exact ⟨r, rfl, rfl⟩
variable {K V : Type} [Inhabited K] [DecidableEq K] [Inhabited V]

theorem ok_pure {σ α : Type} {a b : α} {h h' : σ} (H : (pure a : HeapM σ α) h = Except.ok (b, h')) : b = a ∧ h' = h := by
  cases H; exact ⟨rfl, rfl⟩

/-- What a change of the links of the nodes keeps. own says if it also keeps the owner of each
node, and the length of each list. -/
structure Keeps (own : Bool) (h h' : MemOf K V) : Prop where
  world : h'.world = h.world
  next : h'.heapinternal_Entry.next = h.heapinternal_Entry.next
  data : ∀ r, (h'.heapinternal_Entry.read r).Key = (h.heapinternal_Entry.read r).Key ∧ (h'.heapinternal_Entry.read r).Value = (h.heapinternal_Entry.read r).Value ∧ (h'.heapinternal_Entry.read r).ExpiresAt = (h.heapinternal_Entry.read r).ExpiresAt ∧ (h'.heapinternal_Entry.read r).ExpireBucket = (h.heapinternal_Entry.read r).ExpireBucket
  list : own = true → (∀ r, (h'.heapinternal_Entry.read r).list = (h.heapinternal_Entry.read r).list) ∧ h'.heapinternal_LruList = h.heapinternal_LruList
  lnext : h'.heapinternal_LruList.next = h.heapinternal_LruList.next
  root : ∀ r, (h'.heapinternal_LruList.read r).root = (h.heapinternal_LruList.read r).root

theorem Keeps.refl (own : Bool) (h : MemOf K V) : Keeps own h h :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨fun _ => rfl, rfl⟩, rfl, fun _ => rfl⟩

theorem Keeps.load {own : Bool} {α β : Type} [HasStore (MemOf K V) α β] [RefTo α β] {p : Option (Ref α)} {h h1 h' : MemOf K V} {b : β}
    (F : Keeps own h h1) (H : (Heap.load p : HeapM (MemOf K V) β) h1 = Except.ok (b, h')) : Keeps own h h' := by
  obtain ⟨_, _, _, rfl⟩ := ok_load H; exact F

theorem Keeps.modE {own : Bool} {p : Option (Ref (internal_Entry.Tag' K V))} {f : internal_Entry K V → internal_Entry K V} {h h1 h' : MemOf K V} {u : Unit}
    (F : Keeps own h h1) (H : (Heap.modify p (fun s => pure (f s)) : HeapM (MemOf K V) Unit) h1 = Except.ok (u, h'))
    (hf : ∀ s, ((f s).Key = s.Key ∧ (f s).Value = s.Value ∧ (f s).ExpiresAt = s.ExpiresAt ∧ (f s).ExpireBucket = s.ExpireBucket) ∧ (own = true → (f s).list = s.list)) :
    Keeps own h h' := by
  obtain ⟨r, rfl⟩ : ∃ r, h' = { h1 with heapinternal_Entry := h1.heapinternal_Entry.write r (f (h1.heapinternal_Entry.read r)) } := by
    obtain ⟨r, -, hh⟩ := ok_modify H; exact ⟨r, hh⟩
  have hr : ∀ x, ((h1.heapinternal_Entry.write r (f (h1.heapinternal_Entry.read r))).read x) = if x = r then f (h1.heapinternal_Entry.read r) else h1.heapinternal_Entry.read x := fun x => by rw [Store.read_write]
  refine ⟨F.world, F.next, fun x => ?_, fun ho => ⟨fun x => ?_, (F.list ho).2⟩, F.lnext, F.root⟩
  · show ((h1.heapinternal_Entry.write r _).read x).Key = _ ∧ ((h1.heapinternal_Entry.write r _).read x).Value = _ ∧ ((h1.heapinternal_Entry.write r _).read x).ExpiresAt = _ ∧ ((h1.heapinternal_Entry.write r _).read x).ExpireBucket = _
    rw [hr]; split
    · rename_i hh; subst hh; obtain ⟨⟨a, b, c, d⟩, -⟩ := hf (h1.heapinternal_Entry.read x); rw [a, b, c, d]; exact F.data x
    · exact F.data x
  · show ((h1.heapinternal_Entry.write r _).read x).list = _
    rw [hr]; split
    · rename_i hh; subst hh; rw [(hf _).2 ho]; exact (F.list ho).1 x
    · exact (F.list ho).1 x

theorem Keeps.modL {p : Option (Ref (internal_LruList.Tag' K V))} {f : internal_LruList K V → internal_LruList K V} {h h1 h' : MemOf K V} {u : Unit}
    (F : Keeps false h h1) (H : (Heap.modify p (fun s => pure (f s)) : HeapM (MemOf K V) Unit) h1 = Except.ok (u, h'))
    (hf : ∀ s, (f s).root = s.root) : Keeps false h h' := by
  obtain ⟨r, rfl⟩ : ∃ r, h' = { h1 with heapinternal_LruList := h1.heapinternal_LruList.write r (f (h1.heapinternal_LruList.read r)) } := by
    obtain ⟨r, -, hh⟩ := ok_modify H; exact ⟨r, hh⟩
  refine ⟨F.world, F.next, F.data, by simp, F.lnext, fun x => ?_⟩
  show ((h1.heapinternal_LruList.write r _).read x).root = _
  rw [Store.read_write]; split
  · rename_i hh; subst hh; rw [hf]; exact F.root x
  · exact F.root x

/-- One step of a function: the state so far is in F, and the rest of the run in H. -/
macro "step" F:ident H:ident : tactic => `(tactic| (
  obtain ⟨_, _, H1, $H⟩ := ok_bind $H
  first
    | replace $F := Keeps.load $F H1
    | replace $F := Keeps.modE $F H1 (fun s => ⟨⟨rfl, rfl, rfl, rfl⟩, by simp⟩)
    | replace $F := Keeps.modL $F H1 (fun s => rfl)
  clear H1))

theorem internal_LruList.Init.correct : internal_LruList.Init.spec := by
  intro K V _ _ _ l
  intro h0
  go_verify_heap [internal_LruList.Init]
go_spec internal_LruList.Init.correct

theorem internal_NewList.correct : internal_NewList.spec := by
  intro K V _ _ _
  intro h0
  go_verify_heap [internal_NewList]
go_spec internal_NewList.correct

theorem NewLRU.correct : NewLRU.spec := by
  intro K V _ _ _ size onEvict
  have h_onEvict := fun a0 a1 => GoM.triple_returns (GoFunc.call2 onEvict a0 a1)
  intro h0
  go_verify_heap [NewLRU]
go_spec NewLRU.correct

theorem internal_LruList.move.correct : internal_LruList.move.spec := by
  intro K V _ _ _ l e at' h0
  refine triple_run ?_
  rintro h ⟨rfl, -⟩ u h' H
  have F := Keeps.refl true h
  unfold internal_LruList.move at H
  split at H
  · obtain ⟨-, rfl⟩ := ok_pure H; simp
  · repeat step F H
    obtain ⟨-, rfl⟩ := ok_pure H
    exact ⟨trivial, F.world, F.next, fun r => ⟨(F.list rfl).1 r, F.data r⟩, (F.list rfl).2⟩
go_spec internal_LruList.move.correct

theorem internal_LruList.MoveToFront.correct : internal_LruList.MoveToFront.spec := by
  intro K V _ _ _ l e
  intro h0
  go_verify_heap [internal_LruList.MoveToFront]
go_spec internal_LruList.MoveToFront.correct

theorem internal_LruList.lazyInit.correct : internal_LruList.lazyInit.spec := by
  intro K V _ _ _ l
  intro h0
  go_verify_heap [internal_LruList.lazyInit]
go_spec internal_LruList.lazyInit.correct

theorem internal_LruList.insert.correct : internal_LruList.insert.spec := by
  intro K V _ _ _ l e at' h0
  refine triple_run ?_
  rintro h ⟨rfl, -⟩ u h' H
  have F := Keeps.refl false h
  unfold internal_LruList.insert at H
  repeat step F H
  obtain ⟨-, rfl⟩ := ok_pure H
  exact ⟨trivial, F.world, F.next, F.data, F.lnext, F.root⟩
go_spec internal_LruList.insert.correct

theorem internal_LruList.insertValue.correct : internal_LruList.insertValue.spec := by
  intro K V _ _ _ l k v expiresAt «at»
  intro h0
  go_verify_heap [internal_LruList.insertValue]
go_spec internal_LruList.insertValue.correct

theorem internal_LruList.PushFront.correct : internal_LruList.PushFront.spec := by
  intro K V _ _ _ l k v
  intro h0
  go_verify_heap [internal_LruList.PushFront]
go_spec internal_LruList.PushFront.correct

theorem internal_LruList.Length.correct : internal_LruList.Length.spec := by
  intro K V _ _ _ l
  intro h0
  go_verify_heap [internal_LruList.Length]
go_spec internal_LruList.Length.correct

theorem internal_LruList.Back.correct : internal_LruList.Back.spec := by
  intro K V _ _ _ l
  intro h0
  go_verify_heap [internal_LruList.Back]
go_spec internal_LruList.Back.correct

theorem internal_LruList.Remove.correct : internal_LruList.Remove.spec := by
  intro K V _ _ _ l e h0
  refine triple_run ?_
  rintro h ⟨rfl, -⟩ u h' H
  have F := Keeps.refl false h
  unfold internal_LruList.Remove at H
  repeat step F H
  obtain ⟨-, rfl⟩ := ok_pure H
  exact ⟨trivial, F.world, F.next, F.data, F.lnext, F.root⟩
go_spec internal_LruList.Remove.correct

theorem LRU.removeElement.correct : LRU.removeElement.spec := by
  intro K V _ _ _ c e h0
  exact triple_run fun _ _ _ _ _ => ⟨trivial, trivial⟩
go_spec LRU.removeElement.correct

theorem LRU.removeOldest.correct : LRU.removeOldest.spec := by
  intro K V _ _ _ c
  intro h0
  go_verify_heap [LRU.removeOldest]
go_spec LRU.removeOldest.correct

theorem LRU.Add.correct : LRU.Add.spec := by
  intro K V _ _ _ c key value h0
  exact triple_run fun _ _ _ _ _ => ⟨trivial, trivial⟩
go_spec LRU.Add.correct

theorem LRU.Get.correct : LRU.Get.spec := by
  intro K V _ _ _ c key
  intro h0
  go_verify_heap [LRU.Get]
go_spec LRU.Get.correct

theorem LRU.Contains.correct : LRU.Contains.spec := by
  intro K V _ _ _ c key
  go_verify [LRU.Contains]
go_spec LRU.Contains.correct

theorem LRU.Peek.correct : LRU.Peek.spec := by
  intro K V _ _ _ c key
  intro h0
  go_verify_heap [LRU.Peek]
go_spec LRU.Peek.correct

theorem LRU.Remove.correct : LRU.Remove.spec := by
  intro K V _ _ _ c key
  intro h0
  go_verify_heap [LRU.Remove]
go_spec LRU.Remove.correct

theorem LRU.RemoveOldest.correct : LRU.RemoveOldest.spec := by
  intro K V _ _ _ c
  intro h0
  go_verify_heap [LRU.RemoveOldest]
go_spec LRU.RemoveOldest.correct

theorem LRU.GetOldest.correct : LRU.GetOldest.spec := by
  intro K V _ _ _ c
  intro h0
  go_verify_heap [LRU.GetOldest]
go_spec LRU.GetOldest.correct

theorem internal_Entry.PrevEntry.correct : internal_Entry.PrevEntry.spec := by
  intro K V _ _ _ e
  intro h0
  go_verify_heap [internal_Entry.PrevEntry]
go_spec internal_Entry.PrevEntry.correct

theorem ok_lift {σ α : Type} {x : GoM α} {h h' : σ} {a : α}
    (H : (liftM x : HeapM σ α) h = Except.ok (a, h')) : x = Except.ok a ∧ h' = h := by
  cases x with
  | ok b => cases H; exact ⟨rfl, rfl⟩
  | error e => exact absurd H (by intro hh; cases hh)

theorem ok_get {σ : Type} {h h' s : σ} (H : (get : HeapM σ σ) h = Except.ok (s, h')) : s = h ∧ h' = h := by
  cases H; exact ⟨rfl, rfl⟩

theorem ok_set {α : Type} [Inhabited α] {a b : Slice α} {i : Int64} {v : α} (H : Slice.set a i v = Except.ok b) :
    0 ≤ i.toInt ∧ i.toInt < a.size ∧ b.size = a.size := by
  unfold Slice.set at H
  split at H
  · rename_i hh; cases H; exact ⟨hh.1, hh.2, by simp [Slice.size]⟩
  · exact absurd H (by intro hh; cases hh)

/-- A call with a contract that says that the state stays. -/
theorem same_state {α : Type} {x : HeapM (MemOf K V) α} {P : Prop}
    (T : ∀ h0, ⦃ fun h => h = h0 ∧ P ⦄ x ⦃ fun _ h => True ∧ h.world = h0.world ∧ h.heapinternal_Entry = h0.heapinternal_Entry ∧ h.heapinternal_LruList = h0.heapinternal_LruList; fun _ => True ⦄)
    (hp : P) {h h' : MemOf K V} {a : α} (H : x h = Except.ok (a, h')) : h' = h := by
  have t := (T h).le_wp h ⟨rfl, hp⟩
  rw [StateT.wp_apply_eq] at t
  have t2 : wp (x h) (fun (p : α × MemOf K V) => True ∧ p.2.world = h.world ∧ p.2.heapinternal_Entry = h.heapinternal_Entry ∧ p.2.heapinternal_LruList = h.heapinternal_LruList) (fun _ => True) := t
  rw [H] at t2
  obtain ⟨-, a1, a2, a3⟩ := t2
  cases h; cases h'; cases a1; cases a2; cases a3; rfl

theorem loop_eq {σ β : Type} (l : Lean.Loop) (s : β) (f : Unit → β → HeapM σ (ForInStep β)) :
    forIn l s f = (do match ← f () s with | .done b => pure b | .yield b => forIn l b f) :=
  Lean.Loop.forIn_eq_of_monadTail

/-- The loops of `Keys` and `Values` change no state. -/
theorem walk_same {α : Type} [Inhabited α] (f : internal_Entry K V → α) (n : Nat) :
    ∀ (a : Slice α) (i : Int64) (p : Option (Ref (internal_Entry.Tag' K V))) (h h' : MemOf K V) (r : Slice α × Int64 × Option (Ref (internal_Entry.Tag' K V))),
      (a.size - i.toInt).toNat ≤ n →
      (forIn (Lean.Loop.mk) (a, i, p) (fun (_ : Unit) (s : Slice α × Int64 × Option (Ref (internal_Entry.Tag' K V))) =>
        (if s.2.2.isSome then do
          let e ← Heap.load s.2.2
          let b ← (Slice.set s.1 s.2.1 (f e) : GoM (Slice α))
          let p ← internal_Entry.PrevEntry s.2.2
          pure (ForInStep.yield (b, s.2.1 + 1, p))
        else pure (ForInStep.done (s.1, s.2.1, s.2.2)) : HeapM (MemOf K V) _)) : HeapM (MemOf K V) _) h = Except.ok (r, h') → h' = h := by
  induction n with
  | zero =>
    intro a i p h h' r hn H
    rw [loop_eq] at H
    obtain ⟨_, _, A, B⟩ := ok_bind H
    clear H
    split at A
    · obtain ⟨_, _, _, A2⟩ := ok_bind A
      obtain ⟨_, _, A3, _⟩ := ok_bind A2
      have := ok_set (ok_lift A3).1
      simp at this; omega
    · obtain ⟨rfl, rfl⟩ := ok_pure A
      exact (ok_pure B).2
  | succ n ih =>
    intro a i p h h' r hn H
    rw [loop_eq] at H
    obtain ⟨_, _, A, B⟩ := ok_bind H
    clear H
    split at A
    · obtain ⟨_, _, A1, A2⟩ := ok_bind A
      obtain ⟨_, -, -, rfl⟩ := ok_load A1
      obtain ⟨_, _, A3, A4⟩ := ok_bind A2
      obtain ⟨h2, rfl⟩ := ok_lift A3
      obtain ⟨a1, a2, a3⟩ := ok_set h2
      change 0 ≤ i.toInt at a1
      change i.toInt < a.size at a2
      obtain ⟨_, _, A5, A6⟩ := ok_bind A4
      have := same_state (fun h0 => internal_Entry.PrevEntry.correct _ h0) trivial A5
      subst this
      obtain ⟨rfl, rfl⟩ := ok_pure A6
      refine ih _ _ _ _ _ _ ?_ B
      have hl := a.size_lt
      have hi : (i + 1).toInt = i.toInt + 1 := by
        have hl2 : a.size < 2 ^ 63 := hl
        rw [Int64.toInt_add, Int64.toInt_one, Int.bmod_eq_of_le] <;> omega
      simp only [a3, hi] at hn ⊢
      omega
    · obtain ⟨rfl, rfl⟩ := ok_pure A
      exact (ok_pure B).2

theorem LRU.Keys.correct : LRU.Keys.spec := by
  intro K V _ _ _ c h0
  refine triple_run ?_
  rintro h ⟨rfl, -⟩ u h' H
  unfold LRU.Keys at H
  obtain ⟨_, _, A1, H1⟩ := ok_bind H; obtain ⟨-, rfl⟩ := ok_lift A1
  obtain ⟨_, _, A2, H2⟩ := ok_bind H1
  have := same_state (fun h0 => internal_LruList.Length.correct _ h0) trivial A2
  subst this
  obtain ⟨_, _, A3, H3⟩ := ok_bind H2; obtain ⟨-, rfl⟩ := ok_lift A3
  obtain ⟨_, _, A4, H4⟩ := ok_bind H3; obtain ⟨-, rfl⟩ := ok_lift A4
  obtain ⟨_, _, A5, H5⟩ := ok_bind H4
  have := same_state (fun h0 => internal_LruList.Back.correct _ h0) trivial A5
  subst this
  obtain ⟨_, _, A6, H6⟩ := ok_bind H5
  obtain ⟨-, rfl⟩ := ok_get A6
  obtain ⟨⟨_, _, _⟩, _, A7, H7⟩ := ok_bind H6
  have := walk_same (·.Key) _ _ _ _ _ _ _ (Nat.le_refl _) A7
  subst this
  obtain ⟨-, rfl⟩ := ok_pure H7
  exact ⟨trivial, rfl, rfl, rfl⟩
go_spec LRU.Keys.correct

theorem LRU.Values.correct : LRU.Values.spec := by
  intro K V _ _ _ c h0
  refine triple_run ?_
  rintro h ⟨rfl, -⟩ u h' H
  unfold LRU.Values at H
  obtain ⟨_, _, A1, H1⟩ := ok_bind H; obtain ⟨-, rfl⟩ := ok_lift A1
  obtain ⟨_, _, A2, H2⟩ := ok_bind H1; obtain ⟨-, rfl⟩ := ok_lift A2
  obtain ⟨_, _, A3, H3⟩ := ok_bind H2; obtain ⟨-, rfl⟩ := ok_lift A3
  obtain ⟨_, _, A4, H4⟩ := ok_bind H3
  have := same_state (fun h0 => internal_LruList.Back.correct _ h0) trivial A4
  subst this
  obtain ⟨_, _, A5, H5⟩ := ok_bind H4
  obtain ⟨-, rfl⟩ := ok_get A5
  obtain ⟨⟨_, _, _⟩, _, A6, H6⟩ := ok_bind H5
  have := walk_same (·.Value) _ _ _ _ _ _ _ (Nat.le_refl _) A6
  subst this
  obtain ⟨-, rfl⟩ := ok_pure H6
  exact ⟨trivial, rfl, rfl, rfl⟩
go_spec LRU.Values.correct

theorem LRU.Len.correct : LRU.Len.spec := by
  intro K V _ _ _ c
  intro h0
  go_verify_heap [LRU.Len]
go_spec LRU.Len.correct

theorem LRU.Resize.correct : LRU.Resize.spec := by
  intro K V _ _ _ c size h0
  exact triple_run fun _ _ _ _ _ => ⟨trivial, trivial⟩
go_spec LRU.Resize.correct

theorem internal_LruList.PushFrontExpirable.correct : internal_LruList.PushFrontExpirable.spec := by
  intro K V _ _ _ l k v expiresAt
  intro h0
  go_verify_heap [internal_LruList.PushFrontExpirable]
go_spec internal_LruList.PushFrontExpirable.correct

/-! # The headline theorems

The rest of the file is not about one contract: it says what the calls do, one after the other. -/

section Headline
variable {K V : Type} [Inhabited K] [DecidableEq K] [Inhabited V]

abbrev ERef (K V : Type) := Ref (internal_Entry.Tag' K V)
abbrev EStore (K V : Type) [Inhabited K] [DecidableEq K] [Inhabited V] := Store (internal_Entry.Tag' K V) (internal_Entry K V)

/-- `b` is the node after `a`, in both directions. -/
def Lk (s : EStore K V) (a b : ERef K V) : Prop :=
  (s.read a).next = some b ∧ (s.read b).prev = some a

/-- Each node of the list is linked to the next one. -/
def Chain (s : EStore K V) : List (ERef K V) → Prop
  | a :: b :: l => Lk s a b ∧ Chain s (b :: l)
  | _ => True

@[simp] theorem chain_nil (s : EStore K V) : Chain s [] := trivial
@[simp] theorem chain_one (s : EStore K V) (a : ERef K V) : Chain s [a] := trivial
@[simp] theorem chain_cc (s : EStore K V) (a b : ERef K V) (l : List (ERef K V)) :
    Chain s (a :: b :: l) ↔ Lk s a b ∧ Chain s (b :: l) := Iff.rfl

/-- The nodes `ns` form a ring with the sentinel `r`. -/
def Ring (s : EStore K V) (r : ERef K V) (ns : List (ERef K V)) : Prop :=
  Chain s (r :: (ns ++ [r]))

theorem chain_frame (s t : EStore K V) (l : List (ERef K V))
    (hn : ∀ x ∈ l.dropLast, (t.read x).next = (s.read x).next)
    (hp : ∀ x ∈ l.tail, (t.read x).prev = (s.read x).prev)
    (h : Chain s l) : Chain t l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simp only [chain_cc] at h ⊢
      refine ⟨?_, ih ?_ ?_ h.2⟩
      · have h1 := hn a (by simp)
        have h2 := hp b (by simp)
        exact ⟨h1 ▸ h.1.1, h2 ▸ h.1.2⟩
      · intro x hx; exact hn x (by simp [List.dropLast_cons_cons]; exact Or.inr hx)
      · intro x hx; exact hp x (by simp at hx ⊢; exact Or.inr hx)

theorem chain_mid (s : EStore K V) (l1 l2 : List (ERef K V)) (a : ERef K V) :
    Chain s (l1 ++ a :: l2) ↔ Chain s (l1 ++ [a]) ∧ Chain s (a :: l2) := by
  induction l1 with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp [chain_cc]
    | cons y l =>
      simp only [List.cons_append, chain_cc] at ih ⊢
      rw [ih]; grind

/-- Take the node `e` out of a ring. -/
theorem Ring.out {s t : EStore K V} {r e a b : ERef K V} {xs ys : List (ERef K V)}
    (h : Ring s r (xs ++ e :: ys)) (hnd : (r :: (xs ++ e :: ys)).Nodup)
    (ha : (s.read e).prev = some a) (hb : (s.read e).next = some b)
    (hta : (t.read a).next = some b) (htb : (t.read b).prev = some a)
    (hn : ∀ x, x ≠ a → x ≠ e → (t.read x).next = (s.read x).next)
    (hp : ∀ x, x ≠ b → x ≠ e → (t.read x).prev = (s.read x).prev) :
    Ring t r (xs ++ ys) := by
  obtain ⟨pre, a', hpre⟩ : ∃ pre a', r :: xs = pre ++ [a'] :=
    ⟨(r :: xs).dropLast, (r :: xs).getLast (by simp), (List.dropLast_concat_getLast (by simp)).symm⟩
  obtain ⟨b', post, hpost⟩ : ∃ b' post, ys ++ [r] = b' :: post := by
    cases ys with
    | nil => exact ⟨r, [], rfl⟩
    | cons y ys => exact ⟨y, ys ++ [r], rfl⟩
  have e1 : r :: (xs ++ e :: ys ++ [r]) = pre ++ a' :: e :: b' :: post := by
    have : r :: (xs ++ e :: ys ++ [r]) = (r :: xs) ++ e :: (ys ++ [r]) := by simp
    rw [this, hpre, hpost]; simp
  have e2 : r :: (xs ++ ys ++ [r]) = pre ++ a' :: b' :: post := by
    have : r :: (xs ++ ys ++ [r]) = (r :: xs) ++ (ys ++ [r]) := by simp
    rw [this, hpre, hpost]; simp
  unfold Ring at h ⊢
  rw [e1, chain_mid] at h
  simp only [chain_cc] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ea : a = a' := by have := h2.2; rw [ha] at this; exact Option.some.inj this
  have eb : b = b' := by have := h3.1; rw [hb] at this; exact Option.some.inj this
  subst ea eb
  rw [e2, chain_mid]
  simp only [chain_cc]
  -- which nodes are where
  have n1 : (pre ++ [a]).Nodup := by rw [← hpre]; exact hnd.sublist (by simp)
  have n2 : (b :: post).Nodup := by
    rw [← hpost]
    have : (ys ++ [r]).Perm (r :: ys) := by simpa using List.perm_append_comm (l₁ := ys) (l₂ := [r])
    exact this.nodup_iff.mpr (hnd.sublist (by simp))
  have m1 : ∀ x ∈ pre ++ [a], x ≠ e := by
    intro x hx; rw [← hpre] at hx; rintro rfl; grind
  have m2 : ∀ x ∈ b :: post, x ≠ e := by
    intro x hx; rw [← hpost] at hx; rintro rfl; grind
  have m3 : ∀ x ∈ (pre ++ [a]).tail, x ≠ b := by
    intro x hx; rw [← hpre] at hx; rintro rfl
    have : x ∈ ys ++ [r] := by rw [hpost]; simp
    grind
  have m4 : ∀ x ∈ (b :: post).dropLast, x ≠ a := by
    intro x hx; rw [← hpost] at hx; rintro rfl
    have : x ∈ r :: xs := by rw [hpre]; simp
    simp at hx; grind
  refine ⟨chain_frame s t _ ?_ ?_ h1, ⟨hta, htb⟩, chain_frame s t _ ?_ ?_ h4⟩
  · intro x hx; simp at hx
    exact hn x (by rintro rfl; grind) (m1 x (by simp [hx]))
  · intro x hx; exact hp x (m3 x hx) (m1 x (List.mem_of_mem_tail hx))
  · intro x hx; exact hn x (m4 x hx) (m2 x (List.dropLast_sublist _ |>.subset hx))
  · intro x hx; simp at hx
    exact hp x (by rintro rfl; grind) (m2 x (by simp [hx]))
/-- Put the node `e` after the sentinel. -/
theorem Ring.push {s t : EStore K V} {r e b : ERef K V} {ns : List (ERef K V)}
    (h : Ring s r ns) (hnd : (r :: ns).Nodup) (he : e ∉ r :: ns)
    (hb : (s.read r).next = some b)
    (hr : (t.read r).next = some e) (hen : (t.read e).next = some b)
    (hep : (t.read e).prev = some r) (hbp : (t.read b).prev = some e)
    (hn : ∀ x, x ≠ r → x ≠ e → (t.read x).next = (s.read x).next)
    (hp : ∀ x, x ≠ b → x ≠ e → (t.read x).prev = (s.read x).prev) :
    Ring t r (e :: ns) := by
  obtain ⟨b', post, hpost⟩ : ∃ b' post, ns ++ [r] = b' :: post := by
    cases ns with
    | nil => exact ⟨r, [], rfl⟩
    | cons y ys => exact ⟨y, ys ++ [r], rfl⟩
  unfold Ring at h ⊢
  rw [hpost] at h
  simp only [chain_cc] at h
  have eb : b = b' := by have := h.1.1; rw [hb] at this; exact Option.some.inj this
  subst eb
  simp only [List.cons_append, hpost, chain_cc]
  have n2 : (b :: post).Nodup := by
    rw [← hpost]
    have : (ns ++ [r]).Perm (r :: ns) := by simpa using List.perm_append_comm (l₁ := ns) (l₂ := [r])
    exact this.nodup_iff.mpr hnd
  have m2 : ∀ x ∈ b :: post, x ≠ e := by
    intro x hx; rw [← hpost] at hx; rintro rfl; grind
  have m4 : ∀ x ∈ (b :: post).dropLast, x ≠ r := by
    intro x hx; rw [← hpost] at hx; rintro rfl; simp at hx; grind
  refine ⟨⟨hr, hep⟩, ⟨hen, hbp⟩, chain_frame s t _ ?_ ?_ h.2⟩
  · intro x hx; exact hn x (m4 x hx) (m2 x (List.dropLast_sublist _ |>.subset hx))
  · intro x hx; simp at hx
    exact hp x (by rintro rfl; grind) (m2 x (by simp [hx]))

/-! ## Evaluation of the heap operations -/

@[simp] theorem bind_ap {σ α β : Type} (x : HeapM σ α) (f : α → HeapM σ β) (h : σ) :
    (x >>= f) h = (match x h with | Except.ok p => f p.1 p.2 | Except.error e => Except.error e) := by
  show (StateT.bind x f) h = _
  unfold StateT.bind
  cases hx : x h <;> simp [hx] <;> rfl

@[simp] theorem lift_ap {σ α : Type} (a : α) (h : σ) :
    (liftM (Except.ok a : GoM α) : HeapM σ α) h = Except.ok (a, h) := rfl

@[simp] theorem map_ap {σ α β : Type} (x : HeapM σ α) (f : α → β) (h : σ) :
    (f <$> x) h = (match x h with | Except.ok p => Except.ok (f p.1, p.2) | Except.error e => Except.error e) := by
  show (StateT.map f x) h = _
  unfold StateT.map
  cases x h <;> rfl

@[simp] theorem pure_ap {σ α : Type} (a : α) (h : σ) : (pure a : HeapM σ α) h = Except.ok (a, h) := rfl

@[simp] theorem load_ap {σ α β : Type} [HasWorld σ] [HasStore σ α β] [RefTo α β] (r : Ref α) (h : σ) :
    (Heap.load (some r) : HeapM σ β) h = Except.ok ((HasStore.store h).read r, h) := rfl

@[simp] theorem modify_ap {σ α β : Type} [HasStore σ α β] [RefTo α β] (r : Ref α) (f : β → β) (h : σ) :
    (Heap.modify (some r) (fun s => pure (f s)) : HeapM σ Unit) h =
      Except.ok ((), HasStore.setStore h ((HasStore.store h).write r (f ((HasStore.store h).read r)))) := rfl

@[simp] theorem newAt_ap {σ α β : Type} [inst : HasStore σ α β] (v : β) (h : σ) :
    (Heap.newAt α v : HeapM σ (Option (Ref α))) h =
      Except.ok (some ⟨(inst.store h).next⟩, HasStore.setStore h ((inst.store h).alloc v).2) := rfl

/-- The stores that `HasStore.store` and `setStore` mean here. -/
@[simp] theorem modE (f : internal_Entry K V → internal_Entry K V) (r : ERef K V) (h : MemOf K V) :
    (Heap.modify (some r) (fun s => pure (f s)) : HeapM (MemOf K V) Unit) h =
      Except.ok ((), { h with heapinternal_Entry := h.heapinternal_Entry.write r (f (h.heapinternal_Entry.read r)) }) := rfl

@[simp] theorem modL (f : internal_LruList K V → internal_LruList K V) (r : Ref (internal_LruList.Tag' K V)) (h : MemOf K V) :
    (Heap.modify (some r) (fun s => pure (f s)) : HeapM (MemOf K V) Unit) h =
      Except.ok ((), { h with heapinternal_LruList := h.heapinternal_LruList.write r (f (h.heapinternal_LruList.read r)) }) := rfl

@[simp] theorem loadE (r : ERef K V) (h : MemOf K V) :
    (Heap.load (some r) : HeapM (MemOf K V) (internal_Entry K V)) h = Except.ok (h.heapinternal_Entry.read r, h) := rfl

@[simp] theorem loadL (r : Ref (internal_LruList.Tag' K V)) (h : MemOf K V) :
    (Heap.load (some r) : HeapM (MemOf K V) (internal_LruList K V)) h = Except.ok (h.heapinternal_LruList.read r, h) := rfl

/-- `s` and `t` differ only in the links of the nodes. -/
def SameData (s t : EStore K V) : Prop :=
  t.next = s.next ∧ ∀ x, (t.read x).Key = (s.read x).Key ∧ (t.read x).Value = (s.read x).Value ∧
    (t.read x).list = (s.read x).list

/-- The neighbours of a node of a ring. -/
theorem Ring.nbrs {s : EStore K V} {r e : ERef K V} {xs ys : List (ERef K V)}
    (h : Ring s r (xs ++ e :: ys)) (hnd : (r :: (xs ++ e :: ys)).Nodup) :
    ∃ a b, (s.read e).prev = some a ∧ (s.read e).next = some b ∧ a ≠ e ∧ b ≠ e := by
  obtain ⟨pre, a', hpre⟩ : ∃ pre a', r :: xs = pre ++ [a'] :=
    ⟨(r :: xs).dropLast, (r :: xs).getLast (by simp), (List.dropLast_concat_getLast (by simp)).symm⟩
  obtain ⟨b', post, hpost⟩ : ∃ b' post, ys ++ [r] = b' :: post := by
    cases ys with
    | nil => exact ⟨r, [], rfl⟩
    | cons y ys => exact ⟨y, ys ++ [r], rfl⟩
  have e1 : r :: (xs ++ e :: ys ++ [r]) = pre ++ a' :: e :: b' :: post := by
    have : r :: (xs ++ e :: ys ++ [r]) = (r :: xs) ++ e :: (ys ++ [r]) := by simp
    rw [this, hpre, hpost]; simp
  unfold Ring at h
  rw [e1, chain_mid] at h
  simp only [chain_cc] at h
  refine ⟨a', b', h.2.1.2, h.2.2.1.1, ?_, ?_⟩
  · have : a' ∈ r :: xs := by rw [hpre]; simp
    rintro rfl; grind
  · have : b' ∈ ys ++ [r] := by rw [hpost]; simp
    rintro rfl; grind

theorem Ring.first {s : EStore K V} {r : ERef K V} {ns : List (ERef K V)} (h : Ring s r ns) :
    (s.read r).next = some (ns.headD r) := by
  cases ns <;> (unfold Ring at h; simp at h) <;> first | exact h.1 | exact h.1.1

theorem Ring.last {s : EStore K V} {r : ERef K V} {ns : List (ERef K V)} (h : Ring s r ns) :
    (s.read r).prev = some (ns.getLastD r) := by
  cases hn : ns.reverse with
  | nil => have : ns = [] := by simpa using hn
           subst this; unfold Ring at h; simp at h; exact h.2
  | cons x l =>
    have : ns = l.reverse ++ [x] := by simpa using congrArg List.reverse hn
    subst this
    unfold Ring at h
    have e : r :: (l.reverse ++ [x] ++ [r]) = (r :: l.reverse) ++ x :: [r] := by simp
    rw [e, chain_mid] at h
    simpa using h.2.1.2

/-- `internal_LruList.move` to the front. -/
theorem move_ok (h : MemOf K V) (l : Ref (internal_LruList.Tag' K V)) {e r : ERef K V} {xs ys : List (ERef K V)}
    (hr : Ring h.heapinternal_Entry r (xs ++ e :: ys)) (hnd : (r :: (xs ++ e :: ys)).Nodup) :
    ∃ t, internal_LruList.move (some l) (some e) (some r) h = Except.ok ((), { h with heapinternal_Entry := t }) ∧
      Ring t r (e :: (xs ++ ys)) ∧ SameData h.heapinternal_Entry t := by
  obtain ⟨a, b, ha, hb, hae, hbe⟩ := hr.nbrs hnd
  have hre : r ≠ e := by rintro rfl; grind
  have hnd' : (r :: (xs ++ ys)).Nodup := by grind
  have he : e ∉ r :: (xs ++ ys) := by grind
  -- the store after `e` is out
  let t1 := h.heapinternal_Entry.write a { h.heapinternal_Entry.read a with next := some b }
  let t2 := t1.write b { t1.read b with prev := some a }
  have r2 : Ring t2 r (xs ++ ys) := by
    refine hr.out hnd ha hb ?_ ?_ ?_ ?_ <;> simp only [t2, t1, Store.read_write] <;> grind
  have hc := r2.first
  generalize hcc : (xs ++ ys).headD r = c at hc
  have hce : c ≠ e := by
    rintro rfl
    cases hxy : xs ++ ys with
    | nil => rw [hxy] at hcc; simp at hcc; exact hre hcc
    | cons z zs => rw [hxy] at hcc he; simp at hcc; grind
  let t3 := t2.write e { t2.read e with prev := some r }
  let t4 := t3.write e { t3.read e with next := some c }
  let t5 := t4.write r { t4.read r with next := some e }
  let t6 := t5.write c { t5.read c with prev := some e }
  refine ⟨t6, ?_, ?_, ?_⟩
  · have q1 : (t1.read e).next = some b := by simp only [t1, Store.read_write]; grind
    have q2 : (t1.read e).prev = some a := by simp only [t1, Store.read_write]; grind
    have q3 : (t3.read r).next = some c := by simp only [t3, Store.read_write]; grind
    have q4 : (t4.read e).prev = some r := by simp only [t4, t3, Store.read_write]; grind
    have q5 : (t5.read e).next = some c := by simp only [t5, t4, Store.read_write]; grind
    unfold internal_LruList.move
    have hne : ¬ (some e = some r) := by simpa using hre.symm
    simp only [hne, ite_false, bind_ap, loadE, modE, ha, hb, q1, q2, q3, q4, q5, pure_ap, t1, t2, t3, t4, t5, t6] at *
  · refine r2.push hnd' he hc ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [t6, t5, t4, t3, Store.read_write] <;> grind
  · refine ⟨rfl, fun x => ?_⟩
    simp only [t6, t5, t4, t3, t2, t1, Store.read_write]; grind

/-- `internal_LruList.insert` of a node `e` that is not in the ring, after the sentinel. -/
theorem insert_ok (h : MemOf K V) (l : Ref (internal_LruList.Tag' K V)) {e r : ERef K V} {ns : List (ERef K V)}
    (hr : Ring h.heapinternal_Entry r ns) (hnd : (r :: ns).Nodup) (he : e ∉ r :: ns) :
    ∃ t, internal_LruList.insert (some l) (some e) (some r) h = Except.ok (some e, { h with
        heapinternal_Entry := t
        heapinternal_LruList := h.heapinternal_LruList.write l { h.heapinternal_LruList.read l with len := (h.heapinternal_LruList.read l).len + 1 } }) ∧
      Ring t r (e :: ns) ∧ t.next = h.heapinternal_Entry.next ∧
      (∀ x, (t.read x).Key = (h.heapinternal_Entry.read x).Key ∧ (t.read x).Value = (h.heapinternal_Entry.read x).Value) ∧
      (t.read e).list = some l ∧ ∀ x, x ≠ e → (t.read x).list = (h.heapinternal_Entry.read x).list := by
  have hre : r ≠ e := by rintro rfl; grind
  have hc := hr.first
  generalize hcc : ns.headD r = c at hc
  have hce : c ≠ e := by
    rintro rfl
    cases ns with
    | nil => simp at hcc; exact hre hcc
    | cons z zs => simp at hcc; grind
  let t3 := h.heapinternal_Entry.write e { h.heapinternal_Entry.read e with prev := some r }
  let t4 := t3.write e { t3.read e with next := some c }
  let t5 := t4.write r { t4.read r with next := some e }
  let t6 := t5.write c { t5.read c with prev := some e }
  let t7 := t6.write e { t6.read e with list := some l }
  refine ⟨t7, ?_, ?_, rfl, fun x => ?_, ?_, fun x hx => ?_⟩
  · have q3 : (t3.read r).next = some c := by simp only [t3, Store.read_write]; grind
    have q4 : (t4.read e).prev = some r := by simp only [t4, t3, Store.read_write]; grind
    have q5 : (t5.read e).next = some c := by simp only [t5, t4, Store.read_write]; grind
    unfold internal_LruList.insert
    simp only [bind_ap, loadE, modE, loadL, modL, q3, q4, q5, pure_ap, t3, t4, t5, t6, t7] at *
  · refine hr.push hnd he hc ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [t7, t6, t5, t4, t3, Store.read_write] <;> grind
  · simp only [t7, t6, t5, t4, t3, Store.read_write]; grind
  · simp only [t7, Store.read_write]; grind
  · simp only [t7, t6, t5, t4, t3, Store.read_write]; grind

/-- `internal_LruList.Remove` of a node of the ring. -/
theorem remove_ok (h : MemOf K V) (l : Ref (internal_LruList.Tag' K V)) {e r : ERef K V} {xs ys : List (ERef K V)}
    (hr : Ring h.heapinternal_Entry r (xs ++ e :: ys)) (hnd : (r :: (xs ++ e :: ys)).Nodup) :
    ∃ t, internal_LruList.Remove (some l) (some e) h = Except.ok ((h.heapinternal_Entry.read e).Value, { h with
        heapinternal_Entry := t
        heapinternal_LruList := h.heapinternal_LruList.write l { h.heapinternal_LruList.read l with len := (h.heapinternal_LruList.read l).len - 1 } }) ∧
      Ring t r (xs ++ ys) ∧ t.next = h.heapinternal_Entry.next ∧
      (∀ x, (t.read x).Key = (h.heapinternal_Entry.read x).Key ∧ (t.read x).Value = (h.heapinternal_Entry.read x).Value) ∧
      ∀ x, x ≠ e → (t.read x).list = (h.heapinternal_Entry.read x).list := by
  obtain ⟨a, b, ha, hb, hae, hbe⟩ := hr.nbrs hnd
  let t1 := h.heapinternal_Entry.write a { h.heapinternal_Entry.read a with next := some b }
  let t2 := t1.write b { t1.read b with prev := some a }
  let t3 := t2.write e { t2.read e with next := none }
  let t4 := t3.write e { t3.read e with prev := none }
  let t5 := t4.write e { t4.read e with list := none }
  refine ⟨t5, ?_, ?_, rfl, fun x => ?_, fun x hx => ?_⟩
  · have q1 : (t1.read e).next = some b := by simp only [t1, Store.read_write]; grind
    have q2 : (t1.read e).prev = some a := by simp only [t1, Store.read_write]; grind
    have q3 : (t5.read e).Value = (h.heapinternal_Entry.read e).Value := by
      simp only [t5, t4, t3, t2, t1, Store.read_write]; grind
    unfold internal_LruList.Remove
    simp only [bind_ap, loadE, modE, loadL, modL, ha, hb, q1, q2, q3, pure_ap, t1, t2, t3, t4, t5] at *
  · refine hr.out hnd ha hb ?_ ?_ ?_ ?_ <;> simp only [t5, t4, t3, t2, t1, Store.read_write] <;> grind
  · simp only [t5, t4, t3, t2, t1, Store.read_write]; grind
  · simp only [t5, t4, t3, t2, t1, Store.read_write]; grind

/-! ## The cache -/

/-- The cache `c` holds the nodes `ns`, the newest first. -/
structure Inv (h : MemOf K V) (c : LRU K V) (l : Ref (internal_LruList.Tag' K V)) (r : ERef K V)
    (ns : List (ERef K V)) : Prop where
  list : c.evictList = some l
  root : (h.heapinternal_LruList.read l).root = some r
  len : (h.heapinternal_LruList.read l).len.toInt = ns.length
  ring : Ring h.heapinternal_Entry r ns
  nodup : (r :: ns).Nodup
  valid : ∀ x ∈ r :: ns, h.heapinternal_Entry.valid x
  own : ∀ x ∈ ns, (h.heapinternal_Entry.read x).list = some l
  keys : (ns.map fun x => (h.heapinternal_Entry.read x).Key).Nodup
  items : ∀ k x, c.items.get? k = some x ↔ ∃ n ∈ ns, (h.heapinternal_Entry.read n).Key = k ∧ x = some n
  live : c.items.live = true
  count : c.items.size = ns.length
  pos : 0 < c.size.toInt
  small : c.size.toInt < 2 ^ 62
  bound : ns.length ≤ c.size.toInt
  cb : c.onEvict = none

/-- The pairs of the cache, the newest first. -/
def view (h : MemOf K V) (ns : List (ERef K V)) : List (K × V) :=
  ns.map fun x => ((h.heapinternal_Entry.read x).Key, (h.heapinternal_Entry.read x).Value)

theorem Inv.find {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) {k : K} {x}
    (hk : c.items.get? k = some x) : ∃ e xs ys, x = some e ∧ ns = xs ++ e :: ys ∧
      (h.heapinternal_Entry.read e).Key = k := by
  obtain ⟨e, he, hke, rfl⟩ := (I.items k x).mp hk
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem he
  exact ⟨e, xs, ys, rfl, rfl, hke⟩

/-- The pairs of the other nodes are those with another key. -/
theorem view_others {h : MemOf K V} {e} {xs ys : List (ERef K V)}
    (hk : ((xs ++ e :: ys).map fun x => (h.heapinternal_Entry.read x).Key).Nodup) :
    view h (xs ++ ys) = (view h (xs ++ e :: ys)).filter fun p => p.1 ≠ (h.heapinternal_Entry.read e).Key := by
  simp only [List.map_append, List.map_cons] at hk
  rw [List.nodup_append] at hk
  obtain ⟨h1, h2, h3⟩ := hk
  simp only [List.nodup_cons] at h2
  simp only [view, List.map_append, List.map_cons, List.filter_append, List.filter_cons]
  simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
  congr 1
  · symm; rw [List.filter_eq_self]
    intro p hp; simp only [List.mem_map] at hp; obtain ⟨x, hx, rfl⟩ := hp
    simpa using h3 _ (List.mem_map.mpr ⟨x, hx, rfl⟩) _ (by simp)
  · symm; rw [List.filter_eq_self]
    intro p hp; simp only [List.mem_map] at hp; obtain ⟨x, hx, rfl⟩ := hp
    simp only [decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    intro hh; exact h2.1 (List.mem_map.mpr ⟨x, hx, hh⟩)

theorem moveToFront_ok {h : MemOf K V} {c : LRU K V} {l r} {e : ERef K V} {xs ys}
    (I : Inv h c l r (xs ++ e :: ys)) :
    ∃ t, internal_LruList.MoveToFront (some l) (some e) h = Except.ok ((), { h with heapinternal_Entry := t }) ∧
      Inv { h with heapinternal_Entry := t } c l r (e :: (xs ++ ys)) ∧ SameData h.heapinternal_Entry t := by
  have ho := I.own e (by simp)
  have hf := I.ring.first
  unfold internal_LruList.MoveToFront
  have perm : (e :: (xs ++ ys)).Perm (xs ++ e :: ys) := List.perm_middle.symm
  by_cases hx : xs = []
  · subst hx
    refine ⟨h.heapinternal_Entry, ?_, by simpa using I, rfl, fun x => ⟨rfl, rfl, rfl⟩⟩
    simp at hf
    simp [loadE, loadL, ho, I.root, hf]
  · obtain ⟨t, h1, h2, h3⟩ := move_ok h l I.ring I.nodup
    have hh : (xs ++ e :: ys).headD r ≠ e := by
      cases xs with
      | nil => exact absurd rfl hx
      | cons z zs => have := I.nodup; simp; rintro rfl; grind
    refine ⟨t, ?_, ?_, h3⟩
    · simp only [bind_ap, loadE, loadL, ho, I.root, hf, pure_ap, ne_eq, not_true_eq_false, ite_false,
        Option.some.injEq, hh, decide_false, Bool.false_eq_true, h1]
    · have hm : ∀ x, x ∈ e :: (xs ++ ys) ↔ x ∈ xs ++ e :: ys := fun x => perm.mem_iff
      exact { list := I.list, root := I.root, len := by rw [I.len, perm.length_eq], ring := h2,
              nodup := (perm.cons r).nodup_iff.mpr I.nodup
              valid := fun x hx => by
                have := I.valid x (by simp only [List.mem_cons] at hx ⊢; rcases hx with h | h
                                      · exact Or.inl h
                                      · exact Or.inr ((hm x).mp (by simpa using h)))
                simpa [Store.valid, h3.1] using this
              own := fun x hx => by rw [(h3.2 x).2.2]; exact I.own x ((hm x).mp hx)
              keys := by
                have := (perm.map fun x => (h.heapinternal_Entry.read x).Key).nodup_iff.mpr I.keys
                simpa only [(h3.2 _).1] using this
              items := fun k x => by rw [I.items]; simp only [(h3.2 _).1, hm]
              live := I.live, count := by rw [I.count, perm.length_eq], pos := I.pos, small := I.small
              bound := by rw [perm.length_eq]; exact I.bound
              cb := I.cb }

/-- `Get`, on the list of the pairs. -/
def specGet (k : K) (ps : List (K × V)) : (V × Bool) × List (K × V) :=
  match ps.find? (·.1 = k) with
  | some p => ((p.2, true), p :: ps.filter (·.1 ≠ k))
  | none => ((default, false), ps)

theorem find_view {h : MemOf K V} {e} {xs ys : List (ERef K V)}
    (hk : ((xs ++ e :: ys).map fun x => (h.heapinternal_Entry.read x).Key).Nodup) :
    (view h (xs ++ e :: ys)).find? (·.1 = (h.heapinternal_Entry.read e).Key) =
      some ((h.heapinternal_Entry.read e).Key, (h.heapinternal_Entry.read e).Value) := by
  simp only [List.map_append, List.map_cons] at hk
  rw [List.nodup_append] at hk
  simp only [view, List.map_append, List.map_cons, List.find?_append]
  rw [List.find?_eq_none.mpr]
  · simp
  · intro p hp; simp only [List.mem_map] at hp; obtain ⟨x, hx, rfl⟩ := hp
    simpa using hk.2.2 _ (List.mem_map.mpr ⟨x, hx, rfl⟩) _ (by simp)

/-- **`Get` is the one of an LRU cache**: it does not panic, and the nodes after it are those of `specGet`. -/
theorem Get_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) (k : K) :
    ∃ h' ns', LRU.Get (some c) k h = Except.ok ((specGet k (view h ns)).1, h') ∧
      Inv h' c l r ns' ∧ view h' ns' = (specGet k (view h ns)).2 := by
  unfold LRU.Get
  cases hk : c.items.get? k with
  | none =>
    have hn : (view h ns).find? (·.1 = k) = none := by
      rw [List.find?_eq_none]
      intro p hp; simp only [view, List.mem_map] at hp; obtain ⟨x, hx, rfl⟩ := hp
      simp only [decide_eq_true_eq]
      intro hh
      have := (I.items k (some x)).mpr ⟨x, hx, hh, rfl⟩
      rw [hk] at this; exact absurd this (by simp)
    refine ⟨h, ns, ?_, I, ?_⟩ <;> simp only [specGet, hn]
    simp [Ptr.get, GoMap.has, GoMap.find, hk]
  | some x =>
    obtain ⟨e, xs, ys, rfl, rfl, rfl⟩ := I.find hk
    obtain ⟨t, h1, h2, h3⟩ := moveToFront_ok I
    have hv := find_view I.keys
    refine ⟨_, _, ?_, h2, ?_⟩ <;> simp only [specGet, hv]
    · simp [Ptr.get, GoMap.has, GoMap.find, hk, I.list, h1, (h3.2 _).2.1]
    · rw [← view_others I.keys]
      simp only [view, List.map_cons, (h3.2 _).1, (h3.2 _).2.1]

/-- `Add`, on the list of the pairs: the new pair is the first one, without the old pair of
its key, and the last pair goes if there are more than `size`. The `Bool` says if one went. -/
def specAdd (size : Int) (k : K) (v : V) (ps : List (K × V)) : Bool × List (K × V) :=
  match ps.find? (·.1 = k) with
  | some _ => (false, (k, v) :: ps.filter (·.1 ≠ k))
  | none => if size < ps.length + 1 then (true, ((k, v) :: ps).dropLast) else (false, (k, v) :: ps)

/-- `removeElement` of a node of the cache. The size can be one too small here, as in `Add`. -/
structure Inv' (h : MemOf K V) (c : LRU K V) (l : Ref (internal_LruList.Tag' K V)) (r : ERef K V)
    (ns : List (ERef K V)) : Prop where
  list : c.evictList = some l
  root : (h.heapinternal_LruList.read l).root = some r
  len : (h.heapinternal_LruList.read l).len.toInt = ns.length
  ring : Ring h.heapinternal_Entry r ns
  nodup : (r :: ns).Nodup
  valid : ∀ x ∈ r :: ns, h.heapinternal_Entry.valid x
  own : ∀ x ∈ ns, (h.heapinternal_Entry.read x).list = some l
  keys : (ns.map fun x => (h.heapinternal_Entry.read x).Key).Nodup
  items : ∀ k x, c.items.get? k = some x ↔ ∃ n ∈ ns, (h.heapinternal_Entry.read n).Key = k ∧ x = some n
  live : c.items.live = true
  count : c.items.size = ns.length
  pos : 0 < c.size.toInt
  small : c.size.toInt < 2 ^ 62
  bound : ns.length ≤ c.size.toInt + 1
  cb : c.onEvict = none

theorem removeElement_ok {h : MemOf K V} {c : LRU K V} {l r} {e : ERef K V} {xs ys}
    (I : Inv' h c l r (xs ++ e :: ys)) :
    ∃ h' c', LRU.removeElement (some c) (some e) h = Except.ok (some c', h') ∧
      Inv h' c' l r (xs ++ ys) ∧ c'.size = c.size ∧
      ∀ x, (h'.heapinternal_Entry.read x).Key = (h.heapinternal_Entry.read x).Key ∧
        (h'.heapinternal_Entry.read x).Value = (h.heapinternal_Entry.read x).Value := by
  obtain ⟨t, h1, h2, h3, h4, h5⟩ := remove_ok h l I.ring I.nodup
  have hlen := I.len
  have hb := I.bound
  have hs := I.small
  have hp := I.pos
  have hsub : (r :: (xs ++ ys)).Sublist (r :: (xs ++ e :: ys)) := by simp
  have hne : ∀ x ∈ xs ++ ys, x ≠ e := by
    intro x hx; rintro rfl; have := I.nodup; grind
  have hmem : ∀ x ∈ xs ++ ys, x ∈ xs ++ e :: ys := by grind
  have hget := (I.items (h.heapinternal_Entry.read e).Key (some e)).mpr ⟨e, by simp, rfl, rfl⟩
  have hkne : ∀ x ∈ xs ++ ys, (h.heapinternal_Entry.read x).Key ≠ (h.heapinternal_Entry.read e).Key := by
    intro x hx hh
    have := (I.items (h.heapinternal_Entry.read e).Key (some x)).mpr ⟨x, hmem x hx, hh, rfl⟩
    rw [hget] at this; exact hne x hx (Option.some.inj (Option.some.inj this)).symm
  refine ⟨{ h with
      heapinternal_Entry := t
      heapinternal_LruList := h.heapinternal_LruList.write l { h.heapinternal_LruList.read l with len := (h.heapinternal_LruList.read l).len - 1 } },
    { c with items := c.items.erase (h.heapinternal_Entry.read e).Key }, ?_, ?_, rfl, h4⟩
  · unfold LRU.removeElement
    simp [Ptr.get, Ptr.modify, I.list, h1, (h4 _).1, I.cb]
  · exact { list := I.list, root := by simpa using I.root
            len := by
              simp only [Store.read_write, ite_true, Int64.toInt_sub]
              rw [hlen]; simp at hlen hb ⊢
              rw [Int.bmod_eq_of_le] <;> omega
            ring := h2, nodup := I.nodup.sublist hsub
            valid := fun x hx => by
              have := I.valid x (hsub.subset hx)
              simpa [Store.valid, h3] using this
            own := fun x hx => by rw [h5 x (hne x hx)]; exact I.own x (hmem x hx)
            keys := by
              simp only [(h4 _).1]
              exact I.keys.sublist (by simp)
            items := fun k x => by
              simp only [GoMap.get?_erase, (h4 _).1]
              by_cases hk : k = (h.heapinternal_Entry.read e).Key
              · simp only [hk, ite_true]
                constructor
                · intro hh; exact absurd hh (by simp)
                · rintro ⟨n, hn, hh, _⟩; exact absurd hh (hkne n hn)
              · simp only [hk, ite_false, I.items]
                constructor
                · rintro ⟨n, hn, hh, rfl⟩
                  refine ⟨n, ?_, hh, rfl⟩
                  simp only [List.mem_append, List.mem_cons] at hn ⊢
                  rcases hn with hn | rfl | hn
                  · exact Or.inl hn
                  · exact absurd hh.symm hk
                  · exact Or.inr hn
                · rintro ⟨n, hn, hh, rfl⟩; exact ⟨n, hmem n hn, hh, rfl⟩
            live := I.live
            count := by
              rw [GoMap.size_erase, I.count]
              simp [GoMap.has, hget]
            pos := I.pos, small := I.small
            bound := by simp at hb ⊢; omega
            cb := I.cb }

/-- `PushFront` of a key that is not in the cache, with its entry in the map. -/
theorem pushFront_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) (k : K) (v : V)
    (hk : c.items.get? k = none) :
    ∃ h' e m, internal_LruList.PushFront (some l) k v h = Except.ok (some e, h') ∧
      c.items.insert k (some e) = Except.ok m ∧
      Inv' h' { c with items := m } l r (e :: ns) ∧ view h' (e :: ns) = (k, v) :: view h ns := by
  let e : ERef K V := ⟨h.heapinternal_Entry.next⟩
  let h1 : MemOf K V := { h with heapinternal_Entry := (h.heapinternal_Entry.alloc { Value := v, Key := k }).2 }
  have hfresh : e ∉ r :: ns := fun hm => by have := I.valid e hm; simp [Store.valid, e] at this
  have hold : ∀ x ∈ r :: ns, h1.heapinternal_Entry.read x = h.heapinternal_Entry.read x := fun x hx =>
    Store.read_alloc_valid _ _ _ (I.valid x hx)
  have hnew : h1.heapinternal_Entry.read e = { Value := v, Key := k } := by simp [h1, e]
  have hring : Ring h1.heapinternal_Entry r ns := by
    refine chain_frame _ _ _ ?_ ?_ I.ring
    · intro x hx; have := List.dropLast_sublist _ |>.subset hx
      rw [hold x (by simp at this ⊢; grind)]
    · intro x hx; have := List.mem_of_mem_tail hx
      rw [hold x (by simp at this ⊢; grind)]
  obtain ⟨t, a1, a2, a3, a4, a5, a6⟩ := insert_ok h1 l hring I.nodup hfresh
  have hb := I.bound
  have hs := I.small
  have hlen := I.len
  have hins : c.items.insert k (some e) = Except.ok (c.items.put k (some e)) := by
    unfold GoMap.insert
    rw [ite_eq_right (by simp [I.live]), ite_eq_left (Or.inr (by rw [I.count]; omega))]; rfl
  have hcan : GoMap.canPut c.items k := ⟨I.live, Or.inr (by rw [I.count]; omega)⟩
  have hkeys : ∀ x ∈ ns, (h.heapinternal_Entry.read x).Key ≠ k := by
    intro x hx hh
    have := (I.items k (some x)).mpr ⟨x, hx, hh, rfl⟩
    rw [hk] at this; exact absurd this (by simp)
  have hrd : ∀ x ∈ ns, (t.read x).Key = (h.heapinternal_Entry.read x).Key ∧
      (t.read x).Value = (h.heapinternal_Entry.read x).Value := by
    intro x hx; have := hold x (by simp [hx]); rw [(a4 x).1, (a4 x).2, this]; exact ⟨rfl, rfl⟩
  have hrn : (t.read e).Key = k ∧ (t.read e).Value = v := by
    rw [(a4 e).1, (a4 e).2, hnew]; exact ⟨rfl, rfl⟩
  refine ⟨{ h with
      heapinternal_Entry := t
      heapinternal_LruList := h.heapinternal_LruList.write l { h.heapinternal_LruList.read l with len := (h.heapinternal_LruList.read l).len + 1 } },
    e, _, ?_, hins, ?_, ?_⟩
  · unfold internal_LruList.PushFront internal_LruList.lazyInit internal_LruList.insertValue
    have hn : (h.heapinternal_Entry.read r).next ≠ none := by rw [I.ring.first]; simp
    simp [I.root, hn]
    have a := a1
    simp only [h1, I.root] at a
    exact a
  · exact { list := I.list, root := by simpa [h1] using I.root
            len := by
              simp only [Store.read_write, ite_true, Int64.toInt_add, h1]
              rw [hlen]; simp only [List.length_cons, Int64.toInt_one]
              rw [Int.bmod_eq_of_le] <;> omega
            ring := a2
            nodup := by have := I.nodup; simp at hfresh this ⊢; grind
            valid := fun x hx => by
              simp only [Store.valid, a3, h1, Store.next_alloc]
              simp only [List.mem_cons] at hx
              rcases hx with rfl | rfl | hx
              · have := I.valid x (by simp); simp only [Store.valid] at this; omega
              · simp [e]
              · have := I.valid x (by simp [hx]); simp only [Store.valid] at this; omega
            own := fun x hx => by
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact a5
              · rw [a6 x (by rintro rfl; grind), hold x (by simp [hx])]; exact I.own x hx
            keys := by
              simp only [List.map_cons, List.nodup_cons, hrn.1]
              refine ⟨?_, ?_⟩
              · intro hm; obtain ⟨x, hx, hh⟩ := List.mem_map.mp hm
                exact hkeys x hx (by rw [← (hrd x hx).1]; exact hh)
              · rw [List.map_congr_left fun x hx => (hrd x hx).1]; exact I.keys
            items := fun j x => by
              simp only [GoMap.get?_put _ _ _ _ hcan]
              by_cases hj : j = k
              · subst hj; simp only [ite_true]
                constructor
                · intro hh; exact ⟨e, by simp, hrn.1, (Option.some.inj hh).symm⟩
                · rintro ⟨n, hn, hh, rfl⟩
                  simp only [List.mem_cons] at hn
                  rcases hn with rfl | hn
                  · rfl
                  · exact absurd ((hrd n hn).1 ▸ hh) (hkeys n hn)
              · simp only [hj, ite_false, I.items]
                constructor
                · rintro ⟨n, hn, hh, rfl⟩; exact ⟨n, by simp [hn], by rw [(hrd n hn).1]; exact hh, rfl⟩
                · rintro ⟨n, hn, hh, rfl⟩
                  simp only [List.mem_cons] at hn
                  rcases hn with rfl | hn
                  · exact absurd (hrn.1 ▸ hh).symm hj
                  · exact ⟨n, hn, by rw [← (hrd n hn).1]; exact hh, rfl⟩
            live := GoMap.live_put _ _ _ hcan
            count := by rw [GoMap.size_put _ _ _ hcan]; simp [GoMap.has, hk, I.count]
            pos := I.pos, small := I.small
            bound := by simp; omega
            cb := I.cb }
  · simp only [view, List.map_cons, hrn.1, hrn.2]
    congr 1
    exact List.map_congr_left fun x hx => by rw [(hrd x hx).1, (hrd x hx).2]

/-- A write of the value of the first node. -/
theorem setValue_ok {h : MemOf K V} {c : LRU K V} {l r ns} {e : ERef K V} (I : Inv h c l r (e :: ns)) (v : V) :
    Inv { h with heapinternal_Entry := h.heapinternal_Entry.write e { h.heapinternal_Entry.read e with Value := v } } c l r (e :: ns) ∧
      view { h with heapinternal_Entry := h.heapinternal_Entry.write e { h.heapinternal_Entry.read e with Value := v } } (e :: ns) =
        ((h.heapinternal_Entry.read e).Key, v) :: view h ns := by
  have hs : ∀ x, ((h.heapinternal_Entry.write e { h.heapinternal_Entry.read e with Value := v }).read x).next = (h.heapinternal_Entry.read x).next ∧
      ((h.heapinternal_Entry.write e { h.heapinternal_Entry.read e with Value := v }).read x).prev = (h.heapinternal_Entry.read x).prev ∧
      ((h.heapinternal_Entry.write e { h.heapinternal_Entry.read e with Value := v }).read x).Key = (h.heapinternal_Entry.read x).Key ∧
      ((h.heapinternal_Entry.write e { h.heapinternal_Entry.read e with Value := v }).read x).list = (h.heapinternal_Entry.read x).list := by
    intro x; simp only [Store.read_write]; grind
  constructor
  · exact { list := I.list, root := I.root, len := I.len
            ring := chain_frame _ _ _ (fun x _ => (hs x).1) (fun x _ => (hs x).2.1) I.ring
            nodup := I.nodup, valid := I.valid
            own := fun x hx => by rw [(hs x).2.2.2]; exact I.own x hx
            keys := by simp only [(hs _).2.2.1]; exact I.keys
            items := fun k x => by simp only [(hs _).2.2.1]; exact I.items k x
            live := I.live, count := I.count, pos := I.pos, small := I.small, bound := I.bound, cb := I.cb }
  · simp only [view, List.map_cons, Store.read_write, ite_true]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    have : x ≠ e := by rintro rfl; have := I.nodup; grind
    simp [this]

theorem back_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv' h c l r ns) (hne : ns ≠ []) :
    internal_LruList.Back (some l) h = Except.ok (some (ns.getLast hne), h) := by
  have h1 := I.ring.last
  rw [show ns.getLastD r = ns.getLast hne by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]; rfl] at h1
  have h3 : ¬ (h.heapinternal_LruList.read l).len = 0 := by
    intro hh; have := I.len; rw [hh] at this; simp at this
    exact hne (List.eq_nil_of_length_eq_zero (by omega))
  unfold internal_LruList.Back
  simp [h3, I.root, h1]

/-- **`Add` is the one of an LRU cache**: it does not panic, and the cache after it is that of
`specAdd`. -/
theorem Add_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) (k : K) (v : V) :
    ∃ h' c' ns', LRU.Add (some c) k v h =
        Except.ok (((specAdd c.size.toInt k v (view h ns)).1, some c'), h') ∧
      Inv h' c' l r ns' ∧ c'.size = c.size ∧ view h' ns' = (specAdd c.size.toInt k v (view h ns)).2 := by
  cases hk : c.items.get? k with
  | some x =>
    obtain ⟨e, xs, ys, rfl, rfl, rfl⟩ := I.find hk
    obtain ⟨t, h1, h2, h3⟩ := moveToFront_ok I
    obtain ⟨i3, hv3⟩ := setValue_ok h2 v
    refine ⟨_, c, _, ?_, i3, rfl, ?_⟩ <;> simp only [specAdd, find_view I.keys]
    · unfold LRU.Add
      simp [Ptr.get, GoMap.has, GoMap.find, hk, I.list, h1]
    · rw [hv3, ← view_others I.keys]
      simp only [view, (h3.2 _).1, (h3.2 _).2.1]
  | none =>
    have hn : (view h ns).find? (·.1 = k) = none := by
      rw [List.find?_eq_none]
      intro p hp; simp only [view, List.mem_map] at hp; obtain ⟨x, hx, rfl⟩ := hp
      simp only [decide_eq_true_eq]
      intro hh
      have := (I.items k (some x)).mpr ⟨x, hx, hh, rfl⟩
      rw [hk] at this; exact absurd this (by simp)
    obtain ⟨h1, e, m, a1, a2, J, hv⟩ := pushFront_ok I k v hk
    have hl := J.len
    have hvl : (view h ns).length = ns.length := by simp [view]
    by_cases hbig : c.size.toInt < ns.length + 1
    · obtain ⟨ini, la, hini⟩ : ∃ ini la, e :: ns = ini ++ [la] :=
        ⟨(e :: ns).dropLast, (e :: ns).getLast (by simp), (List.dropLast_concat_getLast (by simp)).symm⟩
      have J2 := J; rw [hini] at J2
      obtain ⟨h2, c2, b1, b2, b3, b4⟩ := removeElement_ok J2
      simp only [I.list] at b1
      have hback := back_ok J (by simp)
      have hla : (e :: ns).getLast (by simp) = la := by simp [hini]
      rw [hla] at hback
      refine ⟨h2, c2, ini, ?_, by simpa using b2, by rw [b3], ?_⟩ <;>
        simp only [specAdd, hn, hvl, hbig, ite_true]
      · unfold LRU.Add LRU.removeOldest internal_LruList.Length
        have : c.size < (h1.heapinternal_LruList.read l).len := by
          simp only [Int64.lt_iff_toInt_lt, hl]; simpa using hbig
        simp [Ptr.get, Ptr.modify, GoMap.has, GoMap.find, hk, I.list, a1, a2, this, hback, b1]
      · rw [← hv, hini]; simp [view, (b4 _).1, (b4 _).2]
    · refine ⟨h1, _, _, ?_, { list := J.list, root := J.root, len := J.len, ring := J.ring, nodup := J.nodup, valid := J.valid, own := J.own, keys := J.keys, items := J.items, live := J.live, count := J.count, pos := J.pos, small := J.small, bound := by simp; omega, cb := J.cb }, rfl, ?_⟩ <;>
        simp only [specAdd, hn, hvl, hbig, ite_false]
      · unfold LRU.Add internal_LruList.Length
        have : ¬ c.size < (h1.heapinternal_LruList.read l).len := by
          simp only [Int64.lt_iff_toInt_lt, hl]; simpa using hbig
        simp [Ptr.get, Ptr.modify, GoMap.has, GoMap.find, hk, I.list, a1, a2, this]
      · exact hv

/-- `NewLRU` gives an empty cache. -/
theorem NewLRU_ok (h : MemOf K V) (size : Int64) (h0 : 0 < size.toInt) (h1 : size.toInt < 2 ^ 62) :
    ∃ h' c l r, NewLRU size none h = Except.ok ((some c, none), h') ∧ Inv h' c l r [] ∧
      c.size = size := by
  have hs : ¬ size ≤ 0 := by simp only [Int64.le_iff_toInt_le]; simp; omega
  let l : Ref (internal_LruList.Tag' K V) := ⟨h.heapinternal_LruList.next⟩
  let r : ERef K V := ⟨h.heapinternal_Entry.next⟩
  unfold NewLRU internal_NewList internal_LruList.Init
  simp only [hs, ite_false]
  simp
  refine ⟨_, _, ⟨rfl, rfl⟩, ⟨l, r, ?_⟩, rfl⟩
  exact { list := rfl, root := by simp [l, r], len := by simp [l]
          ring := by simp [Ring, Lk, r]
          nodup := by simp, valid := by simp [Store.valid, r]
          own := by simp, keys := by simp, items := by simp [GoMap.make, GoMap.get?]
          live := rfl, count := rfl, pos := h0, small := h1, bound := by simp; omega, cb := rfl }

/-- `Len` is the number of pairs. -/
theorem Len_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) :
    ∃ n, LRU.Len (some c) h = Except.ok (n, h) ∧ n.toInt = (view h ns).length ∧ n.toInt ≤ c.size.toInt := by
  refine ⟨_, ?_, by rw [I.len]; simp [view], by rw [I.len]; exact I.bound⟩
  unfold LRU.Len internal_LruList.Length
  simp [Ptr.get, I.list]

/-- The calls of this experiment. -/
inductive Op (K V : Type) where
  | add (k : K) (v : V)
  | get (k : K)

/-- The calls, one after the other, in the model of the Go code. -/
def run (c : Option (LRU K V)) : List (Op K V) → HeapM (MemOf K V) (Option (LRU K V))
  | [] => pure c
  | .add k v :: ops => do let r ← LRU.Add c k v; run r.2 ops
  | .get k :: ops => do let _ ← LRU.Get c k; run c ops

/-- The same calls on a list of pairs. -/
def specRun (size : Int) (ps : List (K × V)) : List (Op K V) → List (K × V)
  | [] => ps
  | .add k v :: ops => specRun size (specAdd size k v ps).2 ops
  | .get k :: ops => specRun size (specGet k ps).2 ops

theorem run_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) (ops : List (Op K V)) :
    ∃ h' c' ns', run (some c) ops h = Except.ok (some c', h') ∧ Inv h' c' l r ns' ∧ c'.size = c.size ∧
      view h' ns' = specRun c.size.toInt (view h ns) ops := by
  induction ops generalizing h c ns with
  | nil => exact ⟨h, c, ns, rfl, I, rfl, rfl⟩
  | cons op ops ih =>
    cases op with
    | add k v =>
      obtain ⟨h1, c1, n1, a1, a2, a3, a4⟩ := Add_ok I k v
      obtain ⟨h2, c2, n2, b1, b2, b3, b4⟩ := ih a2
      exact ⟨h2, c2, n2, by simp [run, a1, b1], b2, by rw [b3, a3], by rw [b4, a3, a4]; rfl⟩
    | get k =>
      obtain ⟨h1, n1, a1, a2, a4⟩ := Get_ok I k
      obtain ⟨h2, c2, n2, b1, b2, b3, b4⟩ := ih a2
      exact ⟨h2, c2, n2, by simp [run, a1, b1], b2, b3, by rw [b4, a4]; rfl⟩

/-- From `NewLRU(size, nil)`, each sequence of `Add` and `Get` ends with no panic, the cache has
the pairs of an LRU cache, and `Len` is at most `size`. -/
theorem lru_ok (h : MemOf K V) (size : Int64) (h0 : 0 < size.toInt) (h1 : size.toInt < 2 ^ 62)
    (ops : List (Op K V)) :
    ∃ h' c' l r ns n, (do let c ← NewLRU size none; run c.1 ops) h = Except.ok (some c', h') ∧
      Inv h' c' l r ns ∧ view h' ns = specRun size.toInt [] ops ∧
      LRU.Len (some c') h' = Except.ok (n, h') ∧ n.toInt ≤ size.toInt := by
  obtain ⟨h1, c, l, r, a1, a2, a3⟩ := NewLRU_ok h size h0 h1
  obtain ⟨h2, c2, n2, b1, b2, b3, b4⟩ := run_ok a2 ops
  obtain ⟨n, c1, _, c3⟩ := Len_ok b2
  exact ⟨h2, c2, l, r, n2, n, by simp [a1, b1], b2, by rw [b4, a3]; rfl, c1, by rw [b3, a3] at c3; exact c3⟩

theorem Inv.weak {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) : Inv' h c l r ns :=
  { list := I.list, root := I.root, len := I.len, ring := I.ring, nodup := I.nodup, valid := I.valid, own := I.own, keys := I.keys, items := I.items, live := I.live, count := I.count, pos := I.pos, small := I.small, bound := by have := I.bound; omega, cb := I.cb }

theorem back_nil {h : MemOf K V} {c : LRU K V} {l r} (I : Inv h c l r []) :
    internal_LruList.Back (some l) h = Except.ok (none, h) := by
  have h3 : (h.heapinternal_LruList.read l).len = 0 := by
    have := I.len; simp at this; exact Int64.toInt_inj.mp (by simpa using this)
  unfold internal_LruList.Back
  simp [h3]

/-- A key that is not in the map is in no pair. -/
theorem Inv.not_found {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) {k : K}
    (hk : c.items.get? k = none) : (view h ns).find? (·.1 = k) = none := by
  rw [List.find?_eq_none]
  intro p hp; simp only [view, List.mem_map] at hp; obtain ⟨x, hx, rfl⟩ := hp
  simp only [decide_eq_true_eq]
  intro hh
  have := (I.items k (some x)).mpr ⟨x, hx, hh, rfl⟩
  rw [hk] at this; exact absurd this (by simp)

/-- `Contains` tells if a pair has the key, and changes nothing. -/
theorem Contains_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) (k : K) :
    LRU.Contains (some c) k = Except.ok ((view h ns).find? (·.1 = k)).isSome := by
  unfold LRU.Contains
  cases hk : c.items.get? k with
  | none => rw [I.not_found hk]; simp [Ptr.get, GoMap.has, hk]; rfl
  | some x =>
    obtain ⟨e, xs, ys, rfl, rfl, rfl⟩ := I.find hk
    rw [find_view I.keys]; simp [Ptr.get, GoMap.has, hk]; rfl

/-- `Peek` gives the value, and changes nothing. -/
theorem Peek_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) (k : K) :
    LRU.Peek (some c) k h = Except.ok ((specGet k (view h ns)).1, h) := by
  unfold LRU.Peek
  cases hk : c.items.get? k with
  | none => simp [specGet, I.not_found hk, Ptr.get, GoMap.has, hk]
  | some x =>
    obtain ⟨e, xs, ys, rfl, rfl, rfl⟩ := I.find hk
    simp [specGet, find_view I.keys, Ptr.get, GoMap.has, GoMap.find, hk]

/-- `Remove` takes the pair of the key away, and tells if there was one. -/
theorem Remove_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) (k : K) :
    ∃ h' c' ns', LRU.Remove (some c) k h =
        Except.ok ((((view h ns).find? (·.1 = k)).isSome, some c'), h') ∧
      Inv h' c' l r ns' ∧ c'.size = c.size ∧ view h' ns' = (view h ns).filter (·.1 ≠ k) := by
  unfold LRU.Remove
  cases hk : c.items.get? k with
  | none =>
    refine ⟨h, c, ns, ?_, I, rfl, ?_⟩
    · rw [I.not_found hk]; simp [Ptr.get, GoMap.has, hk]
    · have := I.not_found hk
      rw [List.find?_eq_none] at this
      exact (List.filter_eq_self.mpr fun p hp => by simpa using this p hp).symm
  | some x =>
    obtain ⟨e, xs, ys, rfl, rfl, rfl⟩ := I.find hk
    obtain ⟨h', c', b1, b2, b3, b4⟩ := removeElement_ok I.weak
    refine ⟨h', c', _, ?_, b2, b3, ?_⟩
    · rw [find_view I.keys]; simp [Ptr.get, GoMap.has, GoMap.find, hk, b1]
    · rw [← view_others I.keys]; simp only [view, (b4 _).1, (b4 _).2]

/-- The oldest pair, and if there is one. -/
def oldest (ps : List (K × V)) : K × V × Bool :=
  match ps.getLast? with
  | some p => (p.1, p.2, true)
  | none => (default, default, false)

/-- `GetOldest` gives the last pair, and changes nothing. -/
theorem GetOldest_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) :
    LRU.GetOldest (some c) h = Except.ok (oldest (view h ns), h) := by
  unfold LRU.GetOldest
  rcases List.eq_nil_or_concat ns with rfl | ⟨xs, e, rfl⟩
  · simp [Ptr.get, I.list, back_nil I, oldest, view]
  · have := back_ok I.weak (by simp)
    simp at this
    simp [Ptr.get, I.list, this, oldest, view]

theorem removeOldest_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) :
    ∃ h' c' ns', LRU.removeOldest (some c) h = Except.ok (some c', h') ∧
      Inv h' c' l r ns' ∧ c'.size = c.size ∧ view h' ns' = (view h ns).dropLast := by
  unfold LRU.removeOldest
  rcases List.eq_nil_or_concat ns with rfl | ⟨xs, e, rfl⟩
  · exact ⟨h, c, [], by simp [Ptr.get, I.list, back_nil I], I, rfl, by simp [view]⟩
  · have hb := back_ok I.weak (by simp)
    obtain ⟨h', c', b1, b2, b3, b4⟩ := removeElement_ok (by simpa using I.weak : Inv' h c l r (xs ++ e :: []))
    simp at hb
    have hl := I.list
    refine ⟨h', c', xs, ?_, by simpa using b2, b3, ?_⟩
    · simp [Ptr.get, hl, hb, b1]
    · simp [view, (b4 _).1, (b4 _).2]

/-- `RemoveOldest` takes the last pair away, and gives it. -/
theorem RemoveOldest_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) :
    ∃ h' c' ns', LRU.RemoveOldest (some c) h =
        Except.ok (((oldest (view h ns)).1, (oldest (view h ns)).2.1, (oldest (view h ns)).2.2, some c'), h') ∧
      Inv h' c' l r ns' ∧ c'.size = c.size ∧ view h' ns' = (view h ns).dropLast := by
  unfold LRU.RemoveOldest
  rcases List.eq_nil_or_concat ns with rfl | ⟨xs, e, rfl⟩
  · exact ⟨h, c, [], by simp [Ptr.get, I.list, back_nil I, oldest, view], I, rfl, by simp [view]⟩
  · have hb := back_ok I.weak (by simp)
    obtain ⟨h', c', b1, b2, b3, b4⟩ := removeElement_ok (by simpa using I.weak : Inv' h c l r (xs ++ e :: []))
    simp at hb
    have hl := I.list
    refine ⟨h', c', xs, ?_, by simpa using b2, b3, ?_⟩
    · simp [Ptr.get, hl, hb, b1, oldest, view, (b4 _).1, (b4 _).2]
    · simp [view, (b4 _).1, (b4 _).2]

/-- The loop of `Resize` removes the oldest pair `n` times. -/
theorem resize_loop (diff : Int64) (n : Nat) : ∀ {h : MemOf K V} {c : LRU K V} {l r ns} (i : Int64),
    Inv h c l r ns → i.toInt + n = diff.toInt →
    ∃ h' c' ns', (forIn (Lean.Loop.mk) (some c, i) (fun (_ : Unit) (s : Option (LRU K V) × Int64) =>
        (if s.2 < diff then do
          let r ← LRU.removeOldest s.1
          pure (ForInStep.yield (r, s.2 + 1))
        else pure (ForInStep.done (s.1, s.2)) : HeapM (MemOf K V) _)) : HeapM (MemOf K V) _) h =
          Except.ok ((some c', diff), h') ∧
      Inv h' c' l r ns' ∧ c'.size = c.size ∧ view h' ns' = (view h ns).take ((view h ns).length - n) := by
  induction n with
  | zero =>
    intro h c l r ns i I hi
    have : i = diff := Int64.toInt_inj.mp (by simpa using hi)
    subst this
    refine ⟨h, c, ns, ?_, I, rfl, by simp⟩
    rw [loop_eq]; simp
  | succ n ih =>
    intro h c l r ns i I hi
    obtain ⟨h1, c1, n1, a1, a2, a3, a4⟩ := removeOldest_ok I
    have hd := diff.toInt_lt
    have hl := i.le_toInt
    have hi1 : (i + 1).toInt = i.toInt + 1 := by
      rw [Int64.toInt_add, Int64.toInt_one, Int.bmod_eq_of_le] <;> omega
    obtain ⟨h2, c2, n2, b1, b2, b3, b4⟩ := ih (i + 1) a2 (by rw [hi1]; omega)
    refine ⟨h2, c2, n2, ?_, b2, by rw [b3, a3], ?_⟩
    · rw [loop_eq]
      have : i < diff := by rw [Int64.lt_iff_toInt_lt]; omega
      simpa [this, a1] using b1
    · rw [b4, a4, List.dropLast_eq_take, List.take_take, List.length_take]; congr 1; omega

/-- The cache after `c.size = size`. -/
theorem Inv.resized {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) {size : Int64}
    (h0 : 0 < size.toInt) (h1 : size.toInt < 2 ^ 62) (hb : (ns.length : Int) ≤ size.toInt) :
    Inv h { c with size := size } l r ns :=
  { list := I.list, root := I.root, len := I.len, ring := I.ring, nodup := I.nodup, valid := I.valid, own := I.own, keys := I.keys, items := I.items, live := I.live, count := I.count, pos := h0, small := h1, bound := hb, cb := I.cb }

/-- `Resize` keeps the `m` newest pairs for a size `m`, and gives the number of those that went. -/
theorem Resize_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) (size : Int64) (m : Nat)
    (hm : size.toInt = m) (h0 : 0 < m) (h1 : m < 2 ^ 62) :
    ∃ h' c' ns' d, LRU.Resize (some c) size h = Except.ok ((d, some c'), h') ∧
      d.toInt = ((view h ns).length - m : Nat) ∧
      Inv h' c' l r ns' ∧ c'.size = size ∧ view h' ns' = (view h ns).take m := by
  obtain ⟨n, a1, a2, a3⟩ := Len_ok I
  have hs := I.small
  have hsub : (n - size).toInt = n.toInt - size.toInt := by
    rw [Int64.toInt_sub, Int.bmod_eq_of_le] <;> omega
  have hlt : (n - size < 0) ↔ (view h ns).length < m := by
    rw [Int64.lt_iff_toInt_lt, hsub, Int64.toInt_zero]; omega
  have hv : ∀ (h : MemOf K V) ns, (view h ns).length = ns.length := fun h ns => by simp [view]
  obtain ⟨d, hd, hds⟩ : ∃ d : Int64, (if n - size < 0 then 0 else n - size) = d ∧
      d.toInt = ((view h ns).length - m : Nat) := by
    refine ⟨_, rfl, ?_⟩
    split
    · rename_i hh; have := hlt.mp hh; rw [Int64.toInt_zero]; omega
    · rename_i hh; have := mt hlt.mpr hh; rw [hsub]; omega
  obtain ⟨h2, c2, n2, b1, b2, b3, b4⟩ := resize_loop d ((view h ns).length - m) 0 I
    (by rw [hds, Int64.toInt_zero]; omega)
  have hview : view h2 n2 = (view h ns).take m := by
    rw [b4]; by_cases hh : (view h ns).length ≤ m
    · rw [List.take_of_length_le (by omega), List.take_of_length_le hh]
    · congr 1; omega
  have hlen : n2.length ≤ m := by rw [← hv h2, hview, List.length_take]; omega
  refine ⟨h2, { c2 with size := size }, n2, d, ?_, hds, b2.resized (by omega) (by omega) (by omega), rfl, hview⟩
  unfold LRU.Resize
  simp at b1
  by_cases hh : n - size < 0
  · simp only [hh, ite_true] at hd; subst hd
    simp [a1, hh, Gadget.forInLoopWithInvariantAndVariant, b1, Ptr.modify, Ptr.get]
  · simp only [hh, ite_false] at hd; subst hd
    simp [a1, hh, Gadget.forInLoopWithInvariantAndVariant, b1, Ptr.modify, Ptr.get]

theorem Ring.prev_of {s : EStore K V} {r e : ERef K V} {xs ys : List (ERef K V)}
    (h : Ring s r (xs ++ e :: ys)) : (s.read e).prev = some (xs.getLastD r) := by
  have hpre : r :: xs = (r :: xs).dropLast ++ [xs.getLastD r] := by
    rcases List.eq_nil_or_concat xs with rfl | ⟨zs, z, rfl⟩
    · simp
    · rw [List.concat_eq_append, ← List.cons_append, List.dropLast_concat]; simp
  obtain ⟨b', post, hpost⟩ : ∃ b' post, ys ++ [r] = b' :: post := by
    cases ys with
    | nil => exact ⟨r, [], rfl⟩
    | cons y ys => exact ⟨y, ys ++ [r], rfl⟩
  have e1 : r :: (xs ++ e :: ys ++ [r]) = (r :: xs).dropLast ++ xs.getLastD r :: e :: b' :: post := by
    have : r :: (xs ++ e :: ys ++ [r]) = (r :: xs) ++ e :: (ys ++ [r]) := by simp
    rw [this, hpost]; conv => lhs; rw [hpre]
    simp
  unfold Ring at h
  rw [e1, chain_mid] at h
  simp only [chain_cc] at h
  exact h.2.1.2

/-- `PrevEntry` gives the node before e, and nil for the first one. -/
theorem PrevEntry_ok {h : MemOf K V} {c : LRU K V} {l r} {e : ERef K V} {xs ys} (I : Inv h c l r (xs ++ e :: ys)) :
    internal_Entry.PrevEntry (some e) h = Except.ok (xs.getLast?, h) := by
  have hp := I.ring.prev_of
  have ho := I.own e (by simp)
  unfold internal_Entry.PrevEntry
  rcases List.eq_nil_or_concat xs with rfl | ⟨zs, z, rfl⟩
  · simp at hp; simp [hp, ho, I.root]
  · have hz : z ≠ r := by rintro rfl; have := I.nodup; simp at this
    simp at hp; simp [hp, ho, I.root, hz]

/-- A slice with the elements xs. -/
def Has {α : Type} (a : Slice α) (xs : List α) : Prop := a.data.toList = xs

theorem set_has {α : Type} [Inhabited α] {a : Slice α} {xs : List α} {x y : α} {ys : List α} (i : Int64) (ha : Has a (xs ++ x :: ys))
    (hi : i.toInt = xs.length) : ∃ b, Slice.set a i y = Except.ok b ∧ Has b (xs ++ y :: ys) := by
  have hs : a.size = xs.length + ys.length + 1 := by
    have := congrArg List.length ha; simp at this; simp [Slice.size]; omega
  refine ⟨_, by unfold Slice.set; rw [ite_eq_left (by omega)]; rfl, ?_⟩
  simp only [Has] at ha ⊢
  rw [Array.toList_setIfInBounds, ha, hi]; simp

/-- The loop of `Keys` and `Values`, where f is the field. -/
theorem walk_loop {α : Type} [Inhabited α] (f : internal_Entry K V → α) {h : MemOf K V} {c : LRU K V} {l r ns}
    (I : Inv h c l r ns) : ∀ (xs ys : List (ERef K V)) (a : Slice α) (i : Int64), ns = xs ++ ys →
      Has a ((ys.reverse.map fun x => f (h.heapinternal_Entry.read x)) ++ List.replicate xs.length default) →
      i.toInt = ys.length →
    ∃ b j, (forIn (Lean.Loop.mk) (a, i, xs.getLast?) (fun (_ : Unit) (s : Slice α × Int64 × Option (ERef K V)) =>
        (if s.2.2.isSome then do
          let e ← Heap.load s.2.2
          let b ← (Slice.set s.1 s.2.1 (f e) : GoM (Slice α))
          let p ← internal_Entry.PrevEntry s.2.2
          pure (ForInStep.yield (b, s.2.1 + 1, p))
        else pure (ForInStep.done (s.1, s.2.1, s.2.2)) : HeapM (MemOf K V) _)) : HeapM (MemOf K V) _) h =
          Except.ok ((b, j, none), h) ∧
      Has b (ns.reverse.map fun x => f (h.heapinternal_Entry.read x)) := by
  intro xs
  induction hn : xs.length generalizing xs with
  | zero =>
    intro ys a i e1 ha hi
    have : xs = [] := List.eq_nil_of_length_eq_zero hn
    subst this
    refine ⟨a, i, ?_, by simpa [e1] using ha⟩
    rw [loop_eq]; simp
  | succ n ih =>
    intro ys a i e1 ha hi
    rcases List.eq_nil_or_concat xs with rfl | ⟨zs, z, rfl⟩
    · simp at hn
    · simp at hn
      subst e1
      obtain ⟨b, b1, b2⟩ := set_has (y := f (h.heapinternal_Entry.read z)) i (by simpa [List.replicate_succ] using ha) (by simpa using hi)
      have hp := PrevEntry_ok (xs := zs) (e := z) (ys := ys) (by simpa using I)
      have hb := I.bound
      have hs := I.small
      have hi1 : (i + 1).toInt = i.toInt + 1 := by
        simp at hb
        rw [Int64.toInt_add, Int64.toInt_one, Int.bmod_eq_of_le] <;> omega
      obtain ⟨b', j, c1, c2⟩ := ih zs hn (z :: ys) b (i + 1) (by simp) (by simpa [hn] using b2) (by rw [hi1]; simp; omega)
      refine ⟨b', j, ?_, c2⟩
      rw [loop_eq]
      simpa [b1, hp] using c1

@[simp] theorem get_ap {σ : Type} (h : σ) : (get : HeapM σ σ) h = Except.ok (h, h) := rfl

theorem back_any {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) :
    internal_LruList.Back (some l) h = Except.ok (ns.getLast?, h) := by
  by_cases hn : ns = []
  · subst hn; simpa using back_nil I
  · rw [back_ok I.weak hn, List.getLast?_eq_some_getLast hn]

theorem make_has {α : Type} [Inhabited α] (n : Int64) (m : Nat) (hn : n.toInt = m) :
    ∃ a, (Slice.make n : GoM (Slice α)) = Except.ok a ∧ Has a (List.replicate m default) := by
  refine ⟨_, by unfold Slice.make; rw [dite_eq_left (by omega)]; rfl, ?_⟩
  simp [Has, hn]

/-- `Keys` gives the keys, the oldest first, and changes nothing. -/
theorem Keys_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) :
    ∃ a, LRU.Keys (some c) h = Except.ok (a, h) ∧ a.data.toList = (view h ns).reverse.map (·.1) := by
  obtain ⟨a, a1, a2⟩ := make_has (α := K) (h.heapinternal_LruList.read l).len ns.length I.len
  obtain ⟨b, j, b1, b2⟩ := walk_loop (·.Key) I ns [] a 0 (by simp) (by simpa using a2) (by simp)
  refine ⟨b, ?_, by rw [b2]; simp [view]⟩
  unfold LRU.Keys internal_LruList.Length
  simp at b1
  simp [Ptr.get, I.list, a1, back_any I, Gadget.forInLoopWithInvariantAndVariant, b1]

/-- `Values` gives the values, the oldest first, and changes nothing. -/
theorem Values_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) :
    ∃ a, LRU.Values (some c) h = Except.ok (a, h) ∧ a.data.toList = (view h ns).reverse.map (·.2) := by
  obtain ⟨a, a1, a2⟩ := make_has (α := V) c.items.len ns.length (by rw [GoMap.toInt_len, I.count])
  obtain ⟨b, j, b1, b2⟩ := walk_loop (·.Value) I ns [] a 0 (by simp) (by simpa using a2) (by simp)
  refine ⟨b, ?_, by rw [b2]; simp [view]⟩
  unfold LRU.Values
  simp at b1
  simp [Ptr.get, I.list, a1, back_any I, Gadget.forInLoopWithInvariantAndVariant, b1]

/-- A call of a method of the cache. The size of `resize` is positive and below 2^62. -/
inductive Call (K V : Type) where
  | add (k : K) (v : V)
  | get (k : K)
  | contains (k : K)
  | peek (k : K)
  | remove (k : K)
  | removeOldest
  | getOldest
  | keys
  | values
  | len
  | resize (size : Int64) (h0 : 0 < size.toInt) (h1 : size.toInt < 2 ^ 62)

/-- What a call returns. -/
inductive Ret (K V : Type) where
  | bool (b : Bool)
  | value (v : V) (ok : Bool)
  | pair (k : K) (v : V) (ok : Bool)
  | keys (ks : List K)
  | values (vs : List V)
  | int (n : Int)

/-- The call in the model of the Go code. -/
def Call.run (c : Option (LRU K V)) : Call K V → HeapM (MemOf K V) (Ret K V × Option (LRU K V))
  | .add k v => do let r ← LRU.Add c k v; pure (.bool r.1, r.2)
  | .get k => do let r ← LRU.Get c k; pure (.value r.1 r.2, c)
  | .contains k => do let r ← (LRU.Contains c k : GoM Bool); pure (.bool r, c)
  | .peek k => do let r ← LRU.Peek c k; pure (.value r.1 r.2, c)
  | .remove k => do let r ← LRU.Remove c k; pure (.bool r.1, r.2)
  | .removeOldest => do let r ← LRU.RemoveOldest c; pure (.pair r.1 r.2.1 r.2.2.1, r.2.2.2)
  | .getOldest => do let r ← LRU.GetOldest c; pure (.pair r.1 r.2.1 r.2.2, c)
  | .keys => do let r ← LRU.Keys c; pure (.keys r.data.toList, c)
  | .values => do let r ← LRU.Values c; pure (.values r.data.toList, c)
  | .len => do let r ← LRU.Len c; pure (.int r.toInt, c)
  | .resize n _ _ => do let r ← LRU.Resize c n; pure (.int r.1.toInt, r.2)

/-- An LRU cache: its size and its pairs, the newest first. -/
structure Cache (K V : Type) where
  size : Nat
  pairs : List (K × V)

/-- The call on an LRU cache. -/
def Call.result (c : Cache K V) : Call K V → Ret K V × Cache K V
  | .add k v => match c.pairs.find? (·.1 = k) with
    | some _ => (.bool false, { c with pairs := (k, v) :: c.pairs.filter (·.1 ≠ k) })
    | none => (.bool (c.size < c.pairs.length + 1), { c with pairs := ((k, v) :: c.pairs).take c.size })
  | .get k => match c.pairs.find? (·.1 = k) with
    | some p => (.value p.2 true, { c with pairs := p :: c.pairs.filter (·.1 ≠ k) })
    | none => (.value default false, c)
  | .contains k => (.bool (c.pairs.find? (·.1 = k)).isSome, c)
  | .peek k => match c.pairs.find? (·.1 = k) with
    | some p => (.value p.2 true, c)
    | none => (.value default false, c)
  | .remove k => (.bool (c.pairs.find? (·.1 = k)).isSome, { c with pairs := c.pairs.filter (·.1 ≠ k) })
  | .removeOldest => (.pair (oldest c.pairs).1 (oldest c.pairs).2.1 (oldest c.pairs).2.2, { c with pairs := c.pairs.dropLast })
  | .getOldest => (.pair (oldest c.pairs).1 (oldest c.pairs).2.1 (oldest c.pairs).2.2, c)
  | .keys => (.keys (c.pairs.reverse.map (·.1)), c)
  | .values => (.values (c.pairs.reverse.map (·.2)), c)
  | .len => (.int c.pairs.length, c)
  | .resize n _ _ => (.int (c.pairs.length - n.toInt.toNat : Nat), { size := n.toInt.toNat, pairs := c.pairs.take n.toInt.toNat })

/-- The calls, one after the other, with what each returns. -/
def runAll (c : Option (LRU K V)) : List (Call K V) → HeapM (MemOf K V) (List (Ret K V) × Option (LRU K V))
  | [] => pure ([], c)
  | o :: os => do let r ← o.run c; let s ← runAll r.2 os; pure (r.1 :: s.1, s.2)

def specAll (c : Cache K V) : List (Call K V) → List (Ret K V) × Cache K V
  | [] => ([], c)
  | o :: os => let r := o.result c; let s := specAll r.2 os; (r.1 :: s.1, s.2)

/-- The cache of a state. -/
def cacheOf (h : MemOf K V) (c : LRU K V) (ns : List (ERef K V)) : Cache K V := ⟨c.size.toInt.toNat, view h ns⟩

theorem call_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) (o : Call K V) :
    ∃ h' c' ns', o.run (some c) h = Except.ok (((o.result (cacheOf h c ns)).1, some c'), h') ∧
      Inv h' c' l r ns' ∧ cacheOf h' c' ns' = (o.result (cacheOf h c ns)).2 := by
  have hp := I.pos
  have hbd := I.bound
  have hv : (view h ns).length = ns.length := by simp [view]
  cases o with
  | add k v =>
    obtain ⟨h1, c1, n1, a1, a2, a3, a4⟩ := Add_ok I k v
    cases hf : (view h ns).find? (·.1 = k) with
    | some p =>
      simp only [specAdd, hf] at a1 a4
      exact ⟨h1, c1, n1, by simp only [Call.run, Call.result, cacheOf, hf, bind_ap, a1, pure_ap], a2,
        by simp only [Call.result, cacheOf, hf, a3, a4]⟩
    | none =>
      simp only [specAdd, hf] at a1 a4
      by_cases hb : c.size.toInt < (view h ns).length + 1
      · simp only [hb, ite_true] at a1 a4
        have hb' : c.size.toInt.toNat < (view h ns).length + 1 := by omega
        refine ⟨h1, c1, n1, by simp only [Call.run, Call.result, cacheOf, hf, bind_ap, a1, pure_ap, hb', decide_true], a2, ?_⟩
        simp only [Call.result, cacheOf, hf, a3, a4, List.dropLast_eq_take, List.length_cons]
        congr 2; omega
      · simp only [hb, ite_false] at a1 a4
        have hb' : ¬ c.size.toInt.toNat < (view h ns).length + 1 := by omega
        refine ⟨h1, c1, n1, by simp only [Call.run, Call.result, cacheOf, hf, bind_ap, a1, pure_ap, hb', decide_false], a2, ?_⟩
        simp only [Call.result, cacheOf, hf, a3, a4]
        rw [List.take_of_length_le (by simp only [List.length_cons]; omega)]
  | get k =>
    obtain ⟨h1, n1, a1, a2, a3⟩ := Get_ok I k
    cases hf : (view h ns).find? (·.1 = k) <;> simp only [specGet, hf] at a1 a3 <;>
      exact ⟨h1, c, n1, by simp only [Call.run, Call.result, cacheOf, hf, bind_ap, a1, pure_ap], a2,
        by simp only [Call.result, cacheOf, hf, a3]⟩
  | contains k => exact ⟨h, c, ns, by simp [Call.run, Call.result, cacheOf, Contains_ok I], I, rfl⟩
  | peek k =>
    refine ⟨h, c, ns, ?_, I, ?_⟩ <;> cases hf : (view h ns).find? (·.1 = k) <;>
      simp [Call.run, Call.result, cacheOf, Peek_ok I, specGet, hf]
  | remove k =>
    obtain ⟨h1, c1, n1, a1, a2, a3, a4⟩ := Remove_ok I k
    exact ⟨h1, c1, n1, by simp [Call.run, Call.result, cacheOf, a1], a2, by simp only [Call.result, cacheOf, a3, a4]⟩
  | removeOldest =>
    obtain ⟨h1, c1, n1, a1, a2, a3, a4⟩ := RemoveOldest_ok I
    exact ⟨h1, c1, n1, by simp [Call.run, Call.result, cacheOf, a1], a2, by simp only [Call.result, cacheOf, a3, a4]⟩
  | getOldest => exact ⟨h, c, ns, by simp [Call.run, Call.result, cacheOf, GetOldest_ok I], I, rfl⟩
  | keys =>
    obtain ⟨a, a1, a2⟩ := Keys_ok I
    exact ⟨h, c, ns, by simp [Call.run, Call.result, cacheOf, a1, a2], I, rfl⟩
  | values =>
    obtain ⟨a, a1, a2⟩ := Values_ok I
    exact ⟨h, c, ns, by simp [Call.run, Call.result, cacheOf, a1, a2], I, rfl⟩
  | len =>
    obtain ⟨n, a1, a2, a3⟩ := Len_ok I
    exact ⟨h, c, ns, by simp [Call.run, Call.result, cacheOf, a1, a2], I, rfl⟩
  | resize n h0 h1 =>
    obtain ⟨h2, c1, n1, d, a1, a2, a3, a4, a5⟩ := Resize_ok I n n.toInt.toNat (by omega) (by omega) (by omega)
    exact ⟨h2, c1, n1, by simp only [Call.run, Call.result, cacheOf, bind_ap, a1, a2, pure_ap], a3, by simp only [Call.result, cacheOf, a4, a5]⟩

theorem runAll_ok (os : List (Call K V)) : ∀ {h : MemOf K V} {c : LRU K V} {l r ns}, Inv h c l r ns →
    ∃ h' c' ns', runAll (some c) os h = Except.ok (((specAll (cacheOf h c ns) os).1, some c'), h') ∧
      Inv h' c' l r ns' ∧ cacheOf h' c' ns' = (specAll (cacheOf h c ns) os).2 := by
  induction os with
  | nil => intro h c l r ns I; exact ⟨h, c, ns, rfl, I, rfl⟩
  | cons o os ih =>
    intro h c l r ns I
    obtain ⟨h1, c1, n1, a1, a2, a3⟩ := call_ok I o
    obtain ⟨h2, c2, n2, b1, b2, b3⟩ := ih a2
    rw [a3] at b1 b3
    exact ⟨h2, c2, n2, by simp [runAll, a1, b1, specAll], b2, b3⟩

/-- **`simplelru` is an LRU cache.** From `NewLRU(size, nil)` with `0 < size < 2^62`, each sequence
of calls ends with no panic, and each call returns what it returns on an LRU cache of that size.
The cache never has more pairs than its size. -/
theorem simplelru_ok (h : MemOf K V) (size : Int64) (h0 : 0 < size.toInt) (h1 : size.toInt < 2 ^ 62)
    (os : List (Call K V)) :
    ∃ h' c', (do let c ← NewLRU size none; runAll c.1 os) h =
        Except.ok (((specAll ⟨size.toInt.toNat, []⟩ os).1, some c'), h') ∧
      (specAll ⟨size.toInt.toNat, []⟩ os).2.pairs.length ≤ (specAll ⟨size.toInt.toNat, []⟩ os).2.size := by
  obtain ⟨h1, c, l, r, a1, a2, a3⟩ := NewLRU_ok h size h0 h1
  obtain ⟨h2, c2, n2, b1, b2, b3⟩ := runAll_ok os a2
  have e : cacheOf h1 c [] = ⟨size.toInt.toNat, []⟩ := by simp only [cacheOf, a3]; rfl
  rw [e] at b1 b3
  refine ⟨h2, c2, by simp only [bind_ap, a1, b1], ?_⟩
  rw [← b3]; have := b2.bound; have hp := b2.pos; simp only [cacheOf, view, List.length_map]; omega

end Headline

end simplelru
