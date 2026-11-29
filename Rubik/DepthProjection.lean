module

public import Rubik.Batch
import Mathlib.Tactic

/-! Project arbitrary slice words to a smaller cube by retaining the moves
at represented depths. -/

@[expose] public section

namespace Rubik.Cube

variable {m k : ℕ}

/-- Look up the reference layer of a turn, or use the identity if its depth is absent. -/
noncomputable def projectTurn (f : Fin (k + 1) → Fin (m + 1)) (t : Move m) :
    Equiv.Perm (Sticker k) :=
  if h : ∃ i, f i = t.2.1.1 then
    permutation (t.1, (Classical.choose h, t.2.1.2), t.2.2)
  else 1

theorem projectTurn_mapMove (f : Fin (k + 1) → Fin (m + 1)) (hf : Function.Injective f)
    (t : Move k) : projectTurn f (mapMove f t) = permutation t := by
  have h : ∃ i, f i = (mapMove f t).2.1.1 := ⟨t.2.1.1, rfl⟩
  have he : Classical.choose h = t.2.1.1 := hf (Classical.choose_spec h)
  rw [projectTurn, dite_eq_left h, he]
  rfl

theorem projectTurn_inverse (f : Fin (k + 1) → Fin (m + 1)) (t : Move m) :
    projectTurn f (inverse t) = (projectTurn f t)⁻¹ := by
  rcases t with ⟨a, ⟨d, s⟩, q⟩
  by_cases h : ∃ i, f i = d <;> cases q <;>
    simp [projectTurn, inverse, h, ← inverse_perm]

theorem mapSticker_projectTurn (f : Fin (k + 1) → Fin (m + 1)) (h0 : f 0 = 0)
    (hf : Function.Injective f) (t : Move m) (s : Sticker k) :
    mapSticker f h0 (projectTurn f t s) = permutation t (mapSticker f h0 s) := by
  by_cases h : ∃ i, f i = t.2.1.1
  · rw [projectTurn, dite_eq_left h]
    rw [mapSticker_turn _ _ _ (fun _ he => hf he)]
    have hd := Classical.choose_spec h
    have ht : mapMove f (t.1, (Classical.choose h, t.2.1.2), t.2.2) = t :=
      Prod.ext rfl (Prod.ext (Prod.ext hd rfl) rfl)
    rw [ht]
  · rw [projectTurn, dite_eq_right h]
    symm
    apply permutation_off_layer
    rw [show coordinate t.1 (mapSticker f h0 s).val.1 = mapCoord f (coordinate t.1 s.val.1)
      from coordinate_mapPosition _ _ _]
    exact fun he => h ⟨(coordinate t.1 s.val.1).1, congrArg Prod.fst he⟩

theorem mapSticker_projectWord (f : Fin (k + 1) → Fin (m + 1)) (h0 : f 0 = 0)
    (hf : Function.Injective f) (word : List (Move m)) (s : Sticker k) :
    mapSticker f h0 (eval (projectTurn f) word s) = eval permutation word (mapSticker f h0 s) := by
  induction word generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [eval_cons, Equiv.Perm.mul_apply, ih, mapSticker_projectTurn f h0 hf]

theorem mapSticker_injective (f : Fin (k + 1) → Fin (m + 1)) (h0 : f 0 = 0)
    (hf : Function.Injective f) : Function.Injective (mapSticker f h0) := by
  rintro ⟨⟨⟨⟨x, sx⟩, ⟨y, sy⟩, ⟨z, sz⟩⟩, normal⟩, hs⟩
    ⟨⟨⟨⟨x', sx'⟩, ⟨y', sy'⟩, ⟨z', sz'⟩⟩, normal'⟩, hs'⟩ he
  simp only [mapSticker, mapSlot, mapPosition, mapCoord, Subtype.mk.injEq,
    Prod.mk.injEq, hf.eq_iff] at he
  rcases he with ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl⟩
  rfl

theorem project_batchWord {d e : Fin (m + 1)} (hd : d ≠ 0) (he : e ≠ 0)
    (hne : d ≠ e) (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (word : List (Move 2)) :
    eval (projectTurn (instantiateDepth d e)) (batchWord rows cols word) =
      eval permutation (batchWord (restrictDepths d e rows) (restrictDepths d e cols) word) := by
  apply Equiv.ext
  intro s
  have hi := instantiateDepth_injective hd he hne
  apply mapSticker_injective _ rfl hi
  rw [mapSticker_projectWord _ rfl hi, mapSticker_batchWord hd he hne rows cols hr hc hr0 hc0]

end Rubik.Cube
