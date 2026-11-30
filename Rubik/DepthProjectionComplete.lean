module

public import Rubik.DepthProjection
import Mathlib.Tactic

/-! Every sticker is represented in a projection to two interior depths.
The order of the depths can be chosen to put a tracked row first. -/

@[expose] public section

namespace Rubik.Cube

private theorem covering_depths {m : ℕ} (hm : 2 ≤ m) (a b : Fin (m + 1)) :
    ∃ d e : Fin (m + 1), d ≠ 0 ∧ e ≠ 0 ∧ d ≠ e ∧
      (a = 0 ∨ a = d ∨ a = e) ∧ (b = 0 ∨ b = d ∨ b = e) := by
  let u : Fin (m + 1) := ⟨1, by omega⟩
  let v : Fin (m + 1) := ⟨2, by omega⟩
  have hu : u ≠ 0 := by intro h; have := congrArg Fin.val h; change 1 = 0 at this; omega
  have hv : v ≠ 0 := by intro h; have := congrArg Fin.val h; change 2 = 0 at this; omega
  have huv : u ≠ v := by intro h; have := congrArg Fin.val h; change 1 = 2 at this; omega
  have spare (d : Fin (m + 1)) : ∃ e : Fin (m + 1), e ≠ 0 ∧ d ≠ e := by
    by_cases h : d = u
    · exact ⟨v, hv, h ▸ huv⟩
    · exact ⟨u, hu, h⟩
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · exact ⟨u, v, hu, hv, huv, Or.inl ha, Or.inl hb⟩
    · obtain ⟨e, he, hbe⟩ := spare b
      exact ⟨b, e, hb, he, hbe, Or.inl ha, Or.inr (Or.inl rfl)⟩
  · by_cases hb : b = 0 ∨ b = a
    · obtain ⟨e, he, hae⟩ := spare a
      exact ⟨a, e, ha, he, hae, Or.inr (Or.inl rfl),
        hb.imp_right fun h => Or.inl h⟩
    · exact ⟨a, b, ha, fun h => hb (Or.inl h), fun h => hb (Or.inr h.symm),
        Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩

private theorem sticker_depth_pair {m : ℕ} (hm : 2 ≤ m) (s : Sticker m) :
    ∃ d e : Fin (m + 1), d ≠ 0 ∧ e ≠ 0 ∧ d ≠ e ∧
      DepthsIn (fun k => k = 0 ∨ k = d ∨ k = e) s := by
  have hz : (coordinate s.val.2.1 s.val.1).1 = 0 := congrArg Prod.fst s.property
  cases haxis : s.val.2.1 with
  | x =>
    obtain ⟨d, e, hd, he, hne, hy, hz'⟩ :=
      covering_depths hm (coordinate .y s.val.1).1 (coordinate .z s.val.1).1
    refine ⟨d, e, hd, he, hne, ?_⟩
    intro a
    cases a
    · exact Or.inl (haxis ▸ hz)
    · exact hy
    · exact hz'
  | y =>
    obtain ⟨d, e, hd, he, hne, hx, hz'⟩ :=
      covering_depths hm (coordinate .x s.val.1).1 (coordinate .z s.val.1).1
    refine ⟨d, e, hd, he, hne, ?_⟩
    intro a
    cases a
    · exact hx
    · exact Or.inl (haxis ▸ hz)
    · exact hz'
  | z =>
    obtain ⟨d, e, hd, he, hne, hx, hy⟩ :=
      covering_depths hm (coordinate .x s.val.1).1 (coordinate .y s.val.1).1
    refine ⟨d, e, hd, he, hne, ?_⟩
    intro a
    cases a
    · exact hx
    · exact hy
    · exact Or.inl (haxis ▸ hz)

private theorem mapSticker_surjective_on_depths {m : ℕ} {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hne : d ≠ e)
    (s : Sticker m) (hs : DepthsIn (fun k => k = 0 ∨ k = d ∨ k = e) s) :
    ∃ ref : Sticker 2, mapSticker (instantiateDepth d e) rfl ref = s := by
  let tag (k : Fin (m + 1)) : Fin 3 := if k = d then 1 else if k = e then 2 else 0
  have htag : tag 0 = 0 := by simp [tag, hd.symm, he.symm]
  refine ⟨mapSticker tag htag s, Subtype.ext ?_⟩
  have h (a : Axis) : instantiateDepth d e (tag (coordinate a s.val.1).1) =
      (coordinate a s.val.1).1 := by
    rcases hs a with ha | ha | ha <;> rw [ha] <;>
      simp [tag, instantiateDepth, hd.symm, he.symm, hne.symm]
  have hx := h .x
  have hy := h .y
  have hz := h .z
  simp only [coordinate] at hx hy hz
  simp [mapSticker, mapSlot, mapPosition, mapCoord, hx, hy, hz]

/-- Equality in the two-depth projections implies equality of complete
sticker actions. If one tracked depth belongs to the chosen rows, it
can be selected as the first depth. -/
theorem eval_eq_of_depth_projections {m : ℕ} (hm : 2 ≤ m) (rows : List (Fin (m + 1)))
    (u v : List (Move m))
    (h : ∀ (d e : Fin (m + 1)), d ≠ 0 → e ≠ 0 → d ≠ e → (e ∈ rows → d ∈ rows) →
      eval (projectTurn (instantiateDepth d e)) u =
        eval (projectTurn (instantiateDepth d e)) v) :
    eval permutation u = eval permutation v := by
  apply Equiv.ext
  intro s
  obtain ⟨d, e, hd, he, hne, hs⟩ := sticker_depth_pair hm s
  have usePair (a b : Fin (m + 1)) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
      (hc : DepthsIn (fun k => k = 0 ∨ k = a ∨ k = b) s)
      (hdir : b ∈ rows → a ∈ rows) :
      eval permutation u s = eval permutation v s := by
    obtain ⟨ref, href⟩ := mapSticker_surjective_on_depths ha hb hab s hc
    rw [← href, ← mapSticker_projectWord _ rfl (instantiateDepth_injective ha hb hab),
      ← mapSticker_projectWord _ rfl (instantiateDepth_injective ha hb hab), h a b ha hb hab hdir]
  by_cases hdrow : d ∈ rows
  · exact usePair d e hd he hne hs (fun _ => hdrow)
  by_cases herow : e ∈ rows
  · exact usePair e d he hd hne.symm (fun a => (hs a).imp_right Or.symm) (fun _ => herow)
  · exact usePair d e hd he hne hs (fun hmem => (herow hmem).elim)

end Rubik.Cube
