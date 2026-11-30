module

public import Rubik.Cube
import Mathlib.Tactic

/-! Combine consecutive turns of the same slice, using its order four. -/

@[expose] public section

namespace Rubik.Cube

theorem quarter_pow_four {m : ℕ} (axis : Axis) (coord : Coord m) :
    quarter axis coord ^ 4 = 1 := by
  apply Equiv.ext
  intro s
  change rotateLayer axis coord
    (rotateLayer axis coord (rotateLayer axis coord (rotateLayer axis coord s))) = s
  exact rotateLayer_four axis coord s

theorem permutation_pow_four {m : ℕ} (turn : Move m) :
    permutation turn ^ 4 = 1 := by
  rcases turn with ⟨axis, coord, angle⟩
  let q := quarter axis coord
  have hq : q ^ 4 = 1 := quarter_pow_four _ _
  cases angle with
  | positive => exact hq
  | half =>
    change (q * q) ^ 4 = 1
    rw [show q * q = q ^ 2 by rw [pow_two], ← pow_mul,
      show 2 * 4 = 4 * 2 by decide, pow_mul, hq, one_pow]
  | negative =>
    change (q⁻¹) ^ 4 = 1
    rw [inv_pow, hq, inv_one]

def combineAngles : Angle → Angle → Option Angle
  | .positive, .positive => some .half
  | .positive, .half => some .negative
  | .positive, .negative => none
  | .half, .positive => some .negative
  | .half, .half => none
  | .half, .negative => some .positive
  | .negative, .positive => none
  | .negative, .half => some .positive
  | .negative, .negative => some .half

private theorem combineAngles_eval {m : ℕ} (axis : Axis) (coord : Coord m) (a b : Angle) :
    eval permutation ((combineAngles a b).toList.map fun angle => (axis, coord, angle)) =
      permutation (axis, coord, b) * permutation (axis, coord, a) := by
  let q := quarter axis coord
  have hfour : q * q * q * q = 1 := by
    simpa only [pow_succ, pow_zero, one_mul] using quarter_pow_four axis coord
  have hthree : q * q * q = q⁻¹ := by
    calc
      q * q * q = q * q * q * q * q⁻¹ := by group
      _ = q⁻¹ := by rw [hfour, one_mul]
  have hhalf : q⁻¹ * q⁻¹ = q * q := by
    simpa only [inverse, permutation, mul_inv_rev] using
      (inverse_perm (axis, coord, Angle.half)).symm
  cases a <;> cases b <;>
    simp only [combineAngles, Option.toList, List.map_cons, List.map_nil, eval_singleton,
      eval_nil, permutation] <;>
    change _ = _ <;>
    first
    | exact hthree.symm
    | simpa only [mul_assoc] using hthree.symm
    | simpa only [mul_assoc] using hfour.symm
    | exact hhalf.symm
    | group

def consReduced {m : ℕ} (turn : Move m) : List (Move m) → List (Move m)
  | [] => [turn]
  | head :: tail =>
    if (turn.1, turn.2.1) = (head.1, head.2.1) then
      ((combineAngles turn.2.2 head.2.2).toList.map fun angle =>
        (turn.1, turn.2.1, angle)) ++ tail
    else turn :: head :: tail

private theorem eval_consReduced {m : ℕ} (turn : Move m) (word : List (Move m)) :
    eval permutation (consReduced turn word) = eval permutation (turn :: word) := by
  cases word with
  | nil => rfl
  | cons head tail =>
    rcases turn with ⟨axis, coord, angle⟩
    rcases head with ⟨axis', coord', angle'⟩
    by_cases he : (axis, coord) = (axis', coord')
    · cases Prod.mk.inj he with
      | intro ha hc =>
        subst axis'
        subst coord'
        simp [consReduced, eval_append, combineAngles_eval, eval_cons, mul_assoc]
    · simp [consReduced, he]

def reduceSliceWord {m : ℕ} (word : List (Move m)) : List (Move m) :=
  word.foldr consReduced []

theorem eval_reduceSliceWord {m : ℕ} (word : List (Move m)) :
    eval permutation (reduceSliceWord word) = eval permutation word := by
  induction word with
  | nil => rfl
  | cons t word ih =>
    simpa only [reduceSliceWord, List.foldr_cons, eval_consReduced, eval_cons] using
      congrArg (fun p => p * permutation t) ih

end Rubik.Cube
