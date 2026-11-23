module

public import Rubik.Batch
import Mathlib.Tactic

/-! The stickers outside the off-diagonal center grid have at most one
nonzero depth. They are projections of a fixed four-by-four cube. -/

@[expose] public section

namespace Rubik.Cube

def OneDepth {m : ℕ} (d : Fin (m + 1)) (s : Sticker m) : Prop :=
  DepthsIn (fun k => k = 0 ∨ k = d) s

def untagDepth {m : ℕ} (d : Fin (m + 1)) : Fin 2 → Fin (m + 1)
  | 0 => 0
  | 1 => d

def tagOne {m : ℕ} (x : Fin (m + 1)) : Fin 2 := if x = 0 then 0 else 1

theorem untagDepth_injective {m : ℕ} {d : Fin (m + 1)} (hd : d ≠ 0) :
    Function.Injective (untagDepth d) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [untagDepth]

/-- The reference copy of the stickers whose depths are zero or `d`. -/
def liftOne {m : ℕ} (d : Fin (m + 1)) (s : Sticker 1) : Sticker m :=
  mapSticker (untagDepth d) rfl s

theorem liftOne_depths {m : ℕ} (d : Fin (m + 1)) (s : Sticker 1) : OneDepth d (liftOne d s) := by
  intro a
  change (coordinate a (mapPosition (untagDepth d) s.val.1)).1 = 0 ∨
    (coordinate a (mapPosition (untagDepth d) s.val.1)).1 = d
  rw [coordinate_mapPosition]
  change untagDepth d (coordinate a s.val.1).1 = 0 ∨ untagDepth d (coordinate a s.val.1).1 = d
  generalize (coordinate a s.val.1).1 = k
  fin_cases k <;> simp [untagDepth]

theorem liftOne_surjective_on {m : ℕ} (d : Fin (m + 1)) (s : Sticker m) (hs : OneDepth d s) :
    ∃ ref : Sticker 1, liftOne d ref = s := by
  refine ⟨mapSticker tagOne (by simp [tagOne]) s, Subtype.ext ?_⟩
  have h (a : Axis) : untagDepth d (tagOne (coordinate a s.val.1).1) = (coordinate a s.val.1).1 := by
    rcases hs a with ha | ha
    · rw [ha]
      simp [tagOne, untagDepth]
    · rw [ha]
      by_cases hd : d = 0 <;> simp [tagOne, untagDepth, hd]
  have hx := h .x
  have hy := h .y
  have hz := h .z
  simp only [coordinate] at hx hy hz
  simp [liftOne, mapSticker, mapSlot, mapPosition, mapCoord, hx, hy, hz]

/-- The local four-by-four action sees the outer slices and the slices at its
one tracked interior depth. All other slice turns are invisible. -/
def projectMove {m : ℕ} (d : Fin (m + 1)) (t : Move m) : Equiv.Perm (Sticker 1) :=
  if t.2.1.1 = 0 then permutation (t.1, (0, t.2.1.2), t.2.2)
  else if t.2.1.1 = d then permutation (t.1, (1, t.2.1.2), t.2.2)
  else 1

theorem projectMove_inverse {m : ℕ} (d : Fin (m + 1)) (t : Move m) :
    projectMove d (inverse t) = (projectMove d t)⁻¹ := by
  rcases t with ⟨axis, ⟨layer, side⟩, angle⟩
  by_cases h₀ : layer = 0 <;> by_cases hd : layer = d <;>
    cases angle <;> simp_all [projectMove, inverse, ← inverse_perm]

theorem liftOne_projectMove {m : ℕ} {d : Fin (m + 1)} (hd : d ≠ 0)
    (t : Move m) (s : Sticker 1) :
    liftOne d (projectMove d t s) = permutation t (liftOne d s) := by
  rcases t with ⟨axis, ⟨layer, side⟩, angle⟩
  by_cases h₀ : layer = 0
  · subst layer
    simp only [projectMove, ite_true]
    exact mapSticker_turn _ rfl (axis, (0, side), angle)
      (fun _ h => untagDepth_injective hd h) s
  by_cases he : layer = d
  · subst layer
    simp only [projectMove, hd, ite_false, ite_true]
    exact mapSticker_turn _ rfl (axis, (1, side), angle)
      (fun _ h => untagDepth_injective hd h) s
  simp only [projectMove, h₀, he, ite_false, Equiv.Perm.one_apply]
  symm
  apply permutation_off_layer
  intro h
  rcases liftOne_depths d s axis with hdepth | hdepth
  · exact h₀ ((congrArg Prod.fst h).symm.trans hdepth)
  · exact he ((congrArg Prod.fst h).symm.trans hdepth)

theorem liftOne_projectWord {m : ℕ} {d : Fin (m + 1)} (hd : d ≠ 0)
    (word : List (Move m)) (s : Sticker 1) :
    liftOne d (eval (projectMove d) word s) = eval permutation word (liftOne d s) := by
  induction word generalizing s with
  | nil => rfl
  | cons t word ih =>
    simp only [eval_cons, Equiv.Perm.mul_apply, ih, liftOne_projectMove hd]

end Rubik.Cube
