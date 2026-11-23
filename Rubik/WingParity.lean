module

public import Rubik.WingCycles
public import Rubik.ExceptionalBound
import Mathlib.Tactic

/-! An interior quarter turn flips exactly one wing orbit's parity. -/

@[expose] public section

namespace Rubik.Cube

open Equiv Equiv.Perm

/-- An oriented wing position is determined by the axis of its interior
coordinate and by the signs of all three coordinates. -/
abbrev WingPosition := Axis × Bool × Bool × Bool

def wingPosition {m : ℕ} (d : Fin (m + 1)) (p : WingPosition) : Position m :=
  let ⟨a, x, y, z⟩ := p
  ((if a = .x then d else 0, x), (if a = .y then d else 0, y), (if a = .z then d else 0, z))

theorem card_wings : Fintype.card WingPosition = 24 := by decide

/-- The four wing positions on an interior slice, in rotation order. -/
def wingRing (a : Axis) (side : Bool) (k : Fin 4) : WingPosition :=
  let u := k.val == 1 || k.val == 2
  let v := k.val == 2 || k.val == 3
  match a with
  | .x => (.x, side, u, v)
  | .y => (.y, v, side, u)
  | .z => (.z, u, v, side)

def wingQuarter (a : Axis) (side : Bool) : Perm WingPosition :=
  swap (wingRing a side 0) (wingRing a side 3) *
    (swap (wingRing a side 0) (wingRing a side 2) * swap (wingRing a side 0) (wingRing a side 1))

theorem sign_wingQuarter (a : Axis) (side : Bool) : sign (wingQuarter a side) = -1 := by
  have h₁ : wingRing a side 0 ≠ wingRing a side 1 := by cases a <;> cases side <;> decide
  have h₂ : wingRing a side 0 ≠ wingRing a side 2 := by cases a <;> cases side <;> decide
  have h₃ : wingRing a side 0 ≠ wingRing a side 3 := by cases a <;> cases side <;> decide
  simp [wingQuarter, sign_swap h₁, sign_swap h₂, sign_swap h₃]

/-- The positive quarter turn on an interior layer, restricted to a wing
orbit at depth `d`. The outer turns are not needed to correct parity. -/
def wingInteriorQuarter {m : ℕ} (d : Fin (m + 1)) (a : Axis) (layer : Coord m) : Perm WingPosition :=
  if layer.1 = d then wingQuarter a layer.2 else 1

private theorem spin_wingPosition {m : ℕ} (d : Fin (m + 1)) (hd : d ≠ 0) (a : Axis)
    (side : Bool) (p : WingPosition) :
    wingPosition d (wingQuarter a side p) =
      if coordinate a (wingPosition d p) = (d, side) then rotatePosition a (wingPosition d p)
      else wingPosition d p := by
  rcases p with ⟨b, x, y, z⟩
  cases a <;> cases b <;> cases side <;> cases x <;> cases y <;> cases z <;>
    simp [wingQuarter, wingRing, wingPosition, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
      coordinate, rotatePosition, reflect, Ne.symm hd]

theorem wingInteriorQuarter_action {m : ℕ} (d : Fin (m + 1)) (hd : d ≠ 0) (a : Axis)
    (layer : Coord m) (hl : layer.1 ≠ 0) (p : WingPosition) {sticker : Sticker m}
    (h : sticker.val.1 = wingPosition d p) :
    (permutation (a, layer, .positive) sticker).val.1 = wingPosition d (wingInteriorQuarter d a layer p) := by
  have he : (permutation (a, layer, .positive) sticker).val.1 =
      if coordinate a sticker.val.1 = layer then rotatePosition a sticker.val.1 else sticker.val.1 := by
    change (rotateLayer a layer sticker).val.1 = _
    unfold rotateLayer
    split <;> rfl
  rw [he, h]
  rcases layer with ⟨e, side⟩
  change e ≠ 0 at hl
  by_cases hed : e = d
  · subst e
    simpa only [wingInteriorQuarter, ite_true] using (spin_wingPosition d hd a side p).symm
  · have hout : coordinate a (wingPosition d p) ≠ (e, side) := by
      have hf : (coordinate a (wingPosition d p)).1 = 0 ∨ (coordinate a (wingPosition d p)).1 = d := by
        rcases p with ⟨b, x, y, z⟩
        cases a <;> cases b <;> simp [wingPosition, coordinate]
      rintro hEq
      rw [hEq] at hf
      exact hf.elim hl hed
    simp [wingInteriorQuarter, hed, hout]

abbrev WingParityTurn (m : ℕ) := Fin m

def parityTurn {m : ℕ} (i : WingParityTurn m) : Move m := (.x, (i.succ, false), .positive)

def projectParityTurn {m : ℕ} (i j : WingParityTurn m) : Perm WingPosition :=
  wingInteriorQuarter i.succ .x (j.succ, false)

theorem projectParityTurn_action {m : ℕ} (i j : WingParityTurn m) (p : WingPosition)
    {sticker : Sticker m} (h : sticker.val.1 = wingPosition i.succ p) :
    (permutation (parityTurn j) sticker).val.1 = wingPosition i.succ (projectParityTurn i j p) :=
  wingInteriorQuarter_action i.succ (Fin.succ_ne_zero _) _ _ (Fin.succ_ne_zero _) p h

/-- The parities of all wing orbits can be made even using at most one
interior quarter turn per orbit. -/
theorem wing_parity_correction {m : ℕ} (p : Fin m → Perm WingPosition) :
    ∃ fix : List (WingParityTurn m), fix.length ≤ m ∧
      ∀ i : Fin m, sign (eval (projectParityTurn i) fix * p i) = 1 := by
  let words (i : Fin m) : List (WingParityTurn m) := if sign (p i) = 1 then [] else [i]
  let fix := (List.finRange m).flatMap words
  refine ⟨fix, ?_, ?_⟩
  · have hl (i : Fin m) : (words i).length ≤ 1 := by unfold words; split <;> simp
    have hs := List.sum_le_length_nsmul ((List.finRange m).map fun i => (words i).length) 1 (by
      intro n hn
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hn
      exact hl i)
    simpa [fix, List.length_flatMap] using hs
  · intro i
    have hoff (j : Fin m) (hji : j ≠ i) : eval (projectParityTurn i) (words j) = 1 := by
      by_cases h : sign (p j) = 1
      · simp [words, h]
      · simp [words, h, projectParityTurn, wingInteriorQuarter,
          show j.succ ≠ i.succ from fun he => hji (Fin.succ_injective _ he)]
    have he := eval_single_block (projectParityTurn i) words i (List.finRange m)
      (List.nodup_finRange m) hoff
    rw [ite_eq_left (List.mem_finRange i)] at he
    change eval (projectParityTurn i) fix = _ at he
    rw [he, Equiv.Perm.sign_mul]
    rcases Int.units_eq_one_or (sign (p i)) with h | h
    · simp [words, h]
    · simp [words, h, sign_wingQuarter, projectParityTurn, wingInteriorQuarter]

end Rubik.Cube
