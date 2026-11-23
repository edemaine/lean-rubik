module

public import Rubik.Exceptional
public import Rubik.Physical61Data
import Mathlib.Tactic

/-! Cover the surface by the off-diagonal grid and the four-by-four projections. -/

@[expose] public section

namespace Rubik.Cube

private theorem faceSticker_surjective {m : ℕ} (p : Sticker m) :
    ∃ f h v, faceSticker f h v = p := by
  rcases p with ⟨⟨⟨x, y, z⟩, axis, side⟩, hs⟩
  change coordinate axis (x, y, z) = (0, side) at hs
  cases axis <;> cases side
  · change x = (0, false) at hs
    subst x
    exact ⟨(.x, false), z, y, rfl⟩
  · change x = (0, true) at hs
    subst x
    exact ⟨(.x, true), reflect z, y, Subtype.ext (by simp [faceSticker])⟩
  · change y = (0, false) at hs
    subst y
    exact ⟨(.y, false), x, z, rfl⟩
  · change y = (0, true) at hs
    subst y
    exact ⟨(.y, true), x, reflect z, Subtype.ext (by simp [faceSticker])⟩
  · change z = (0, false) at hs
    subst z
    exact ⟨(.z, false), reflect x, y, Subtype.ext (by simp [faceSticker])⟩
  · change z = (0, true) at hs
    subst z
    exact ⟨(.z, true), x, y, rfl⟩

private theorem faceSticker_oneDepth {m : ℕ} (f : Face) (h v : Coord m) (d : Fin (m + 1))
    (hh : h.1 = 0 ∨ h.1 = d) (hv : v.1 = 0 ∨ v.1 = d) :
    OneDepth d (faceSticker f h v) := by
  intro a
  rcases f with ⟨axis, side⟩
  cases axis <;> cases side <;> cases a <;>
    simp [faceSticker, coordinate, reflect, hh, hv]

private theorem faceFromIndex (f : Face) : speffzFace (faceIndex f).val = f := by
  rcases f with ⟨axis, side⟩
  cases axis <;> cases side <;> rfl

private def wireOnFace (f : Face) (k : Fin 4) : Fin 24 :=
  ⟨4 * (faceIndex f).val + k.val, by have hf := (faceIndex f).isLt; have hk := k.isLt; omega⟩

private theorem speffz_wire {m : ℕ} (f : Face) (k : Fin 4) (d e : Fin (m + 1)) :
    speffz d e (wireOnFace f k) =
      match k.val with
      | 0 => faceSticker f (e, false) (d, true)
      | 1 => faceSticker f (d, true) (e, true)
      | 2 => faceSticker f (e, true) (d, false)
      | _ => faceSticker f (d, false) (e, false) := by
  have hdiv : (wireOnFace f k).val / 4 = (faceIndex f).val := by
    change (4 * (faceIndex f).val + k.val) / 4 = _
    omega
  have hmod : (wireOnFace f k).val % 4 = k.val := by
    change (4 * (faceIndex f).val + k.val) % 4 = _
    omega
  simp [speffz, hdiv, hmod, faceFromIndex, reflect]
  fin_cases k <;> rfl

private theorem faceSticker_has_wire {m : ℕ} (f : Face) (h v : Coord m) :
    ∃ (d e : Fin (m + 1)) (k : Fin 24), (d = h.1 ∧ e = v.1 ∨ d = v.1 ∧ e = h.1) ∧
      speffz d e k = faceSticker f h v := by
  rcases h with ⟨x, h⟩
  rcases v with ⟨y, v⟩
  cases h <;> cases v
  · exact ⟨x, y, wireOnFace f 3, Or.inl ⟨rfl, rfl⟩, speffz_wire f 3 x y⟩
  · exact ⟨y, x, wireOnFace f 0, Or.inr ⟨rfl, rfl⟩, speffz_wire f 0 y x⟩
  · exact ⟨y, x, wireOnFace f 2, Or.inr ⟨rfl, rfl⟩, speffz_wire f 2 y x⟩
  · exact ⟨x, y, wireOnFace f 1, Or.inl ⟨rfl, rfl⟩, speffz_wire f 1 x y⟩

private theorem exists_interior_index {m : ℕ} (d : Fin (m + 1)) (hd : d ≠ 0) :
    ∃ i : Fin m, i.succ = d := by
  have hval : d.val ≠ 0 := fun h => hd (Fin.ext h)
  refine ⟨⟨d.val - 1, by omega⟩, Fin.ext ?_⟩
  change d.val - 1 + 1 = d.val
  omega

theorem sticker_covered {m : ℕ} (hm : 0 < m) (p : Sticker m) :
    (∃ i : Fin m, OneDepth i.succ p) ∨
      ∃ (i j : Fin m) (k : Fin 24), i ≠ j ∧ speffz i.succ j.succ k = p := by
  obtain ⟨f, h, v, rfl⟩ := faceSticker_surjective p
  have hone (d : Fin (m + 1)) (hh : h.1 = 0 ∨ h.1 = d) (hv : v.1 = 0 ∨ v.1 = d) :
      ∃ i : Fin m, OneDepth i.succ (faceSticker f h v) := by
    by_cases hd : d = 0
    · have hh₀ : h.1 = 0 := by simpa [hd] using hh
      have hv₀ : v.1 = 0 := by simpa [hd] using hv
      exact ⟨⟨0, hm⟩, faceSticker_oneDepth f h v _ (Or.inl hh₀) (Or.inl hv₀)⟩
    · obtain ⟨i, rfl⟩ := exists_interior_index d hd
      exact ⟨i, faceSticker_oneDepth f h v _ hh hv⟩
  by_cases hh : h.1 = 0
  · exact Or.inl (hone v.1 (Or.inl hh) (Or.inr rfl))
  by_cases hv : v.1 = 0
  · exact Or.inl (hone h.1 (Or.inr rfl) (Or.inl hv))
  by_cases heq : h.1 = v.1
  · exact Or.inl (hone v.1 (Or.inr heq) (Or.inr rfl))
  obtain ⟨d, e, k, hp, hslot⟩ := faceSticker_has_wire f h v
  have hd : d ≠ 0 := hp.elim (fun h => h.1 ▸ hh) (fun h => h.1 ▸ hv)
  have he : e ≠ 0 := hp.elim (fun h => h.2 ▸ hv) (fun h => h.2 ▸ hh)
  have hne : d ≠ e := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact heq; exact Ne.symm heq
  obtain ⟨i, rfl⟩ := exists_interior_index d hd
  obtain ⟨j, rfl⟩ := exists_interior_index e he
  exact Or.inr ⟨i, j, k, fun h => hne (congrArg Fin.succ h), hslot⟩

end Rubik.Cube
