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


private theorem relevantPart_zero {m : ℕ} (d : Fin (m + 1)) (w : List (Move m)) :
    eval (projectMove 0) (relevantPart d w) = eval (projectMove 0) w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    by_cases h : t.2.1.1 = 0 ∨ t.2.1.1 = d
    · simpa [relevantPart, h, eval_cons] using congrArg (fun p => p * projectMove 0 t) ih
    · have hn : t.2.1.1 ≠ 0 := fun he => h (Or.inl he)
      have hd : t.2.1.1 ≠ d := fun he => h (Or.inr he)
      simp [relevantPart, eval_cons, projectMove, hn, hd] at ih ⊢
      exact ih

private theorem eval_product {M G H : Type*} [Monoid G] [Monoid H]
    (f : M → G) (g : M → H) (w : List M) :
    eval (fun t => (f t, g t)) w = (eval f w, eval g w) := by
  induction w with
  | nil => rfl
  | cons t w ih => simp only [eval_cons, ih]; rfl

/-- The bounded correction from exceptional preprocessing uses one
interior depth and has trivial outer-only action. -/
theorem localCorrectionWord_scope {m : ℕ} (d : Fin (m + 1)) (w : List (Move m)) :
    let u := localCorrectionWord d w
    u.length ≤ exceptionalConstant ∧
      (∀ t ∈ u, t.2.1.1 = 0 ∨ t.2.1.1 = d) ∧ eval (projectMove 0) u = 1 := by
  let initial := undo inverse (relevantPart 0 w) ++ relevantPart d w
  obtain ⟨hp, hlen, hmem⟩ := shortenWord_spec (fun t => (projectMove 0 t, projectMove d t)) initial
  change (shortenWord _ initial).length ≤ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · change (shortenWord _ initial).length < Fintype.card (LocalPermutation × LocalPermutation) at hlen
    rw [Fintype.card_prod] at hlen
    rw [exceptionalConstant, pow_two]
    exact hlen.le
  · intro t ht
    rcases List.mem_append.mp (hmem t ht) with h | h
    · simp only [undo, List.mem_map, List.mem_reverse] at h
      obtain ⟨v, hv, rfl⟩ := h
      have hv0 : v.2.1.1 = 0 := by simpa using (List.mem_filter.mp hv).2
      left
      rcases v with ⟨a,c,θ⟩
      cases θ <;> exact hv0
    · exact of_decide_eq_true (List.mem_filter.mp h).2
  · rw [eval_product, eval_product] at hp
    have h := congrArg Prod.fst hp
    change eval (projectMove 0) (localCorrectionWord d w) = eval (projectMove 0) initial at h
    rw [h, show initial = undo inverse (relevantPart 0 w) ++ relevantPart d w from rfl,
      eval_append, eval_undo _ _ (projectMove_inverse 0), relevantPart_zero, relevantPart_zero,
      mul_inv_cancel]

/-- Evaluate one center orbit after the exceptional preprocessor using its
common outer prefix and the local packets at its row and column depths. -/
theorem exceptionalPrep_center {m : ℕ} (scramble : List (Move m)) (i j : Fin m) (k : Fin 24) :
    let undoWord := undo inverse scramble
    let pre := shortenWord (projectMove 0) (relevantPart 0 undoWord)
    let localWords := fun a : Fin m => localCorrectionWord a.succ undoWord
    eval permutation (exceptionalPrep scramble) (speffz i.succ j.succ k) =
      eval permutation (pre ++
        ((List.finRange m).filter fun a => a.succ == i.succ || a.succ == j.succ).flatMap localWords)
        (speffz i.succ j.succ k) := by
  intro u pre localWords
  exact centerCorrection_skip (Fin.succ_ne_zero i) (Fin.succ_ne_zero j) localWords
    (fun a => (localCorrectionWord_scope a.succ u).2.1)
    (fun a => (localCorrectionWord_scope a.succ u).2.2) pre (List.finRange m) k

end Rubik.Cube
