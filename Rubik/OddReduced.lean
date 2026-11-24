module

public import Rubik.OddExceptional
import Mathlib.Tactic

/-! The corners, middle edges, and face centers use the same move model on
every odd cube as they do on the three-by-three. -/

@[expose] public section

namespace Rubik.Cube.Odd

/-- The positions with only outer or middle coordinates. -/
def ReducedSticker {m : ℕ} (s : Sticker m) : Prop :=
  ∀ a, ∀ c ∈ coordinate a s.val.1, c.1 = 0

def liftReduced {m : ℕ} (s : Sticker 0) : Sticker m :=
  mapSticker (fun _ => 0) rfl s

def liftReducedMove {m : ℕ} (t : Move 0) : Move m :=
  (t.1, mapCoord (fun _ => 0) t.2.1, t.2.2)

def projectReduced {m : ℕ} : Move m → Option (Move 0)
  | (a, none, angle) => some (a, none, angle)
  | (a, some (d, side), angle) =>
    if d = 0 then some (a, some (0, side), angle) else none

theorem liftReduced_surjective {m : ℕ} (s : Sticker m) (hs : ReducedSticker s) :
    ∃ z, liftReduced z = s := by
  refine ⟨mapSticker (fun _ => 0) rfl s, Subtype.ext ?_⟩
  have h (a : Axis) : mapCoord (fun _ => 0)
      (mapCoord (fun _ : Fin (m + 1) => (0 : Fin 1)) (coordinate a s.val.1)) =
      coordinate a s.val.1 := by
    cases hc : coordinate a s.val.1 with
    | none => rfl
    | some c =>
      have hz := hs a c (by rw [hc]; simp)
      rcases c with ⟨d, b⟩
      change d = 0 at hz
      subst d
      rfl
  have hx := h .x
  have hy := h .y
  have hz := h .z
  simp only [coordinate] at hx hy hz
  exact Prod.ext (Prod.ext hx (Prod.ext hy hz)) rfl

theorem reduced_lift {m : ℕ} (s : Sticker 0) : ReducedSticker (liftReduced (m := m) s) := by
  intro a c hc
  change c ∈ coordinate a (mapSlot (fun _ => 0) s.val).1 at hc
  rw [coordinate_mapSlot] at hc
  cases h : coordinate a s.val.1 with
  | none => simp [mapCoord, h] at hc
  | some d =>
    have hc' : Cube.mapCoord (fun _ => 0) d = c := by simpa [mapCoord, h] using hc
    rw [← hc']
    rfl

private theorem reduced_inject {m : ℕ} : Function.Injective (fun _ : Fin 1 => (0 : Fin (m + 1))) :=
  fun _ _ _ => Subsingleton.elim _ _

private theorem liftReduced_turn {m : ℕ} (t : Move m) (s : Sticker 0) :
    liftReduced (match projectReduced t with | none => s | some u => permutation u s) =
      permutation t (liftReduced s) := by
  rcases t with ⟨a, c, angle⟩
  cases c with
  | none => exact mapSticker_turn _ rfl reduced_inject a none angle s
  | some c =>
    rcases c with ⟨d, side⟩
    by_cases hd : d = 0
    · subst d
      exact mapSticker_turn _ rfl reduced_inject a (some (0, side)) angle s
    · have hl : coordinate a (liftReduced s).val.1 ≠ some (d, side) := by
        intro he
        exact hd (reduced_lift s a (d, side) (by rw [he]; simp))
      have hf : rotateLayer a (some (d, side)) (liftReduced s) = liftReduced s := by
        simp only [rotateLayer, hl, ite_false]
      simp only [projectReduced, hd, ite_false]
      cases angle
      · exact hf.symm
      · change liftReduced s = rotateLayer a (some (d, side))
            (rotateLayer a (some (d, side)) (liftReduced s))
        rw [hf, hf]
      · change liftReduced s = rotateLayer a (some (d, side))
            (rotateLayer a (some (d, side)) (rotateLayer a (some (d, side)) (liftReduced s)))
        rw [hf, hf, hf]

theorem liftReduced_word {m : ℕ} (w : List (Move m)) (s : Sticker 0) :
    liftReduced (eval permutation (w.filterMap projectReduced) s) =
      eval permutation w (liftReduced s) := by
  induction w generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [eval_cons, Equiv.Perm.mul_apply, ← liftReduced_turn]
    cases h : projectReduced t with
    | none => simpa only [List.filterMap_cons, h] using ih s
    | some u => simpa only [List.filterMap_cons, h, eval_cons, Equiv.Perm.mul_apply] using ih (permutation u s)

theorem projectReduced_lift {m : ℕ} (w : List (Move 0)) :
    ((w.map (liftReducedMove (m := m))).filterMap projectReduced) = w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rcases t with ⟨a, _ | ⟨d,side⟩, angle⟩
    · simp [liftReducedMove, mapCoord, projectReduced, ih]
    · have hd : d = 0 := by
        apply Fin.ext
        have h := d.isLt
        change d.val < 1 at h
        change d.val = 0
        omega
      subst d
      simp [liftReducedMove, mapCoord, Cube.mapCoord, projectReduced, ih]

def OuterTurn {m : ℕ} (t : Move m) : Prop :=
  ∃ b, t.2.1 = some (0, b)

/-- The full 3×3 diameter statement needed to obtain the paper's 20-turn
bound. It concerns outer-turn words in the face-turn metric. -/
def OuterDiameterLE (k : ℕ) : Prop :=
  ∀ w : List (Move 0), (∀ t ∈ w, OuterTurn t) →
    ∃ u : List (Move 0), u.length ≤ k ∧ (∀ t ∈ u, OuterTurn t) ∧
      execute u (execute w solved) = solved

/-- Transfer a 3×3 diameter bound to the corner, middle-edge, and face-center
stickers of an odd cube after the reduced scramble has been expressed using
outer turns. -/
theorem solve_reduced_of_outer {m k : ℕ} (hdiam : OuterDiameterLE k)
    (scramble : List (Move m)) (outer : List (Move 0)) (ho : ∀ t ∈ outer, OuterTurn t)
    (he : eval permutation (scramble.filterMap projectReduced) = eval permutation outer) :
    ∃ word : List (Move m), word.length ≤ k ∧ (∀ t ∈ word, OuterTurn t) ∧
      ∀ s : Sticker m, ReducedSticker s → execute word (execute scramble solved) s = solved s := by
  obtain ⟨u, hu, hout, hsol⟩ := hdiam outer ho
  let w := u.map (liftReducedMove (m := m))
  refine ⟨w, by simpa [w] using hu, ?_, ?_⟩
  · intro t ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    obtain ⟨b, hb⟩ := hout v hv
    exact ⟨b, by simp [liftReducedMove, hb, mapCoord, Cube.mapCoord]⟩
  · intro s hs
    obtain ⟨ref, rfl⟩ := liftReduced_surjective s hs
    have hrew (v : List (Move m)) (z : Sticker 0) :
        (eval permutation v).symm (liftReduced z) =
          liftReduced ((eval permutation (v.filterMap projectReduced)).symm z) := by
      apply (Equiv.symm_apply_eq _).mpr
      rw [← liftReduced_word, Equiv.apply_symm_apply]
    change solved ((eval permutation scramble).symm ((eval permutation w).symm (liftReduced ref))) =
      solved (liftReduced ref)
    rw [hrew w, hrew scramble, he, show w.filterMap projectReduced = u from projectReduced_lift u]
    exact congrFun hsol ref

end Rubik.Cube.Odd
