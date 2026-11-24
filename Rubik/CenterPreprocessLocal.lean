module

public import Rubik.DiagonalCycles
import Mathlib.Tactic

/-! An outer-neutral correction at one depth can be skipped when
preparing the colors of an orbit at two other depths. -/

@[expose] public section

namespace Rubik.Cube

private theorem speffz_depths {m : ℕ} (d e : Fin (m + 1)) (k : Fin 24) :
    DepthsIn (fun x => x = 0 ∨ x = d ∨ x = e) (speffz d e k) := by
  intro a
  fin_cases k <;> cases a <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
    exact Or.inr (Or.inr rfl)

private theorem tagOne_speffz {m : ℕ} {d e : Fin (m + 1)} (hd : d ≠ 0) (he : e ≠ 0)
    (k : Fin 24) : mapSticker tagOne (by simp [tagOne]) (speffz d e k) = diagonalWire k := by
  have h₀ : tagOne (0 : Fin (m + 1)) = 0 := by simp [tagOne]
  have h₁ : tagOne d = 1 := by simp [tagOne, hd]
  have h₂ : tagOne e = 1 := by simp [tagOne, he]
  apply Subtype.ext
  fin_cases k <;>
    norm_num [speffz, diagonalWire, faceSticker, speffzFace, reflect, mapSticker, mapSlot,
      mapPosition, mapCoord, h₀, h₁, h₂]

private theorem tagOne_remote_turn {m : ℕ} {d e a : Fin (m + 1)}
    (had : a ≠ d) (hae : a ≠ e) (t : Move m)
    (ht : t.2.1.1 = 0 ∨ t.2.1.1 = a) (k : Fin 24) :
    mapSticker tagOne (by simp [tagOne]) (permutation t (speffz d e k)) =
      projectMove 0 t (mapSticker tagOne (by simp [tagOne]) (speffz d e k)) := by
  rcases t with ⟨axis, ⟨x,side⟩,angle⟩
  by_cases hx : x = 0
  · subst x
    simp only [projectMove, ite_true]
    have h := mapSticker_turn (fun x : Fin (m + 1) => tagOne x) (by simp [tagOne])
      (axis, (0,side),angle) (fun v hv => by simpa [tagOne] using hv) (speffz d e k)
    exact h
  · have hxa : x = a := ht.resolve_left hx
    have hfix : permutation (axis, (x,side),angle) (speffz d e k) = speffz d e k := by
      apply permutation_off_layer
      intro hh
      have he := congrArg Prod.fst hh
      rcases speffz_depths d e k axis with h0 | hD | hE
      · exact hx (he.symm.trans h0)
      · exact had (hxa.symm.trans (he.symm.trans hD))
      · exact hae (hxa.symm.trans (he.symm.trans hE))
    simp [projectMove, hx, hfix]

theorem outerNeutral_fixes_center {m : ℕ} {d e a : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (had : a ≠ d) (hae : a ≠ e) (w : List (Move m))
    (hlocal : ∀ t ∈ w, t.2.1.1 = 0 ∨ t.2.1.1 = a)
    (houter : eval (projectMove 0) w = 1) (k : Fin 24) :
    eval permutation w (speffz d e k) = speffz d e k := by
  let tag : Sticker m → Sticker 1 := mapSticker tagOne (by simp [tagOne])
  have htag : tag ∘ speffz d e = diagonalWire := funext (tagOne_speffz hd he)
  have heval (v : List (Move m)) (hv : ∀ t ∈ v, t.2.1.1 = 0 ∨ t.2.1.1 = a) (k : Fin 24) :
      tag (eval permutation v (speffz d e k)) = eval (projectMove 0) v (tag (speffz d e k)) := by
    induction v generalizing k with
    | nil => rfl
    | cons t v ih =>
      obtain ⟨j, hj⟩ := move_preserves_orbit d e t k
      have ht := tagOne_remote_turn had hae t (hv t (by simp)) k
      change tag (permutation t (speffz d e k)) = _ at ht
      simp only [eval_cons, Equiv.Perm.mul_apply, hj]
      rw [ih (fun s hs => hv s (List.mem_cons_of_mem _ hs)), ← hj]
      exact congrArg (fun s : Sticker 1 => eval (projectMove 0) v s) ht
  obtain ⟨j, hj⟩ := word_preserves_orbit d e w k
  have hn := heval w hlocal k
  rw [houter, Equiv.Perm.one_apply, hj] at hn
  have eq : j = k := speffz_injective (m := 1) 1 1 (by
    change (tag ∘ speffz d e) j = (tag ∘ speffz d e) k at hn
    rw [htag] at hn
    exact hn)
  rwa [eq] at hj

/-- A center orbit only needs the common prefix and the correction words
at its own two depths. -/
theorem centerCorrection_skip {m : ℕ} {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (blocks : Fin m → List (Move m))
    (hlocal : ∀ i t, t ∈ blocks i → t.2.1.1 = 0 ∨ t.2.1.1 = i.succ)
    (houter : ∀ i, eval (projectMove 0) (blocks i) = 1)
    (pre : List (Move m)) (indices : List (Fin m)) (k : Fin 24) :
    eval permutation (pre ++ indices.flatMap blocks) (speffz d e k) =
      eval permutation (pre ++ (indices.filter fun i => i.succ == d || i.succ == e).flatMap blocks)
        (speffz d e k) := by
  have h (v : List (Fin m)) (j : Fin 24) :
      eval permutation (v.flatMap blocks) (speffz d e j) =
        eval permutation ((v.filter fun i => i.succ == d || i.succ == e).flatMap blocks)
          (speffz d e j) := by
    induction v generalizing j with
    | nil => rfl
    | cons i v ih =>
      have hh := word_preserves_orbit d e (blocks i) j
      by_cases hi : i.succ = d ∨ i.succ = e
      · have yes : (i.succ == d || i.succ == e) = true := by simpa using hi
        simp only [List.filter_cons, yes, ite_true, List.flatMap_cons, eval_append, Equiv.Perm.mul_apply]
        obtain ⟨l, hl⟩ := hh
        rw [hl]
        exact ih l
      · have no : (i.succ == d || i.succ == e) = false := by simpa using hi
        have hf := outerNeutral_fixes_center hd he (fun h => hi (Or.inl h))
          (fun h => hi (Or.inr h)) (blocks i) (hlocal i) (houter i) j
        simp only [List.filter_cons, no, Bool.false_eq_true, ite_false, List.flatMap_cons, eval_append, Equiv.Perm.mul_apply]
        rw [hf, ih]
  rw [eval_append, eval_append, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  obtain ⟨j, hj⟩ := word_preserves_orbit d e pre k
  rw [hj]
  exact h indices j

end Rubik.Cube
