/-
Proofs of the contracts in Lru.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.lru.lru_gen

open Go2Lean Std.WP

namespace examples.lru

theorem New.correct : New.spec := by
  intro K V _ _ _ _ capacity
  go_verify [New]
go_spec New.correct

theorem find.correct : find.spec := by
  intro K V _ _ _ _ entries k
  vcgen [find]
  all_goals go_auto
go_spec find.correct

theorem Cache.Get.correct : Cache.Get.spec := by
  intro K V _ _ _ _ c k
  go_verify [Cache.Get]
go_spec Cache.Get.correct

theorem Cache.Put.correct : Cache.Put.spec := by
  intro K V _ _ _ _ c k v
  vcgen [Cache.Put]
  -- `find` found k at i.
  case vc18 =>
    go_norm
    rename_i i _ e1 e2 hf h1 h2 _ _ _ _ hi
    refine ⟨i.toInt, ⟨⟨hi, by omega⟩, ?_⟩, by simp [h1.2, h2.2]⟩
    simpa [h1.2, h2.2] using hf.2.1 hi
  -- A new entry when the cache is not full: append puts it at the old length.
  case vc28 =>
    go_norm
    rename_i c1 _ e _ h1 _ _ _ _ _
    refine ⟨(c1.entries.data.size : Int), ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩ <;> simp [h1.2]
  -- The cache is full: the new entry goes at `old`.
  case vc42 =>
    go_norm
    rename_i e _ h1 _ _ _ _ _ _ _ _ _ _
    refine ⟨old.toInt, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩ <;> simp [h1.2]
  all_goals go_auto
go_spec Cache.Put.correct

theorem Cache.Len.correct : Cache.Len.spec := by
  intro K V _ _ _ _ c
  go_verify [Cache.Len]
go_spec Cache.Len.correct

end examples.lru
